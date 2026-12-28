import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1aa1742c855) (leaf 0x122894))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1da3ac5686d)) (.fork (leaf 0x14622c41803) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be3646b897)) (.fork (leaf 0x1da1b43584d) (leaf 0x1318b2))) (.fork (.fork (leaf 0x10ca17) (leaf 0xee19c1b827)) (.fork (leaf 0x1762bc558a3) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x19e3346588b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1b22644b889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf21d439865) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1ee3cc738e3)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1aa334648c5)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16224447889) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x108a0f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023e440879)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21a432849) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x640a813024043084)) (.fork (leaf 0x15a29451825) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021e434859) (leaf 0x13c848))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc157b2f4)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x2b03603c0600b21582a018) (leaf 0x124898))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1fe3bc738af)) (.fork (leaf 0x15626c45883) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1f23646b8c9)) (.fork (leaf 0xde1ac3384f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xca13424845) (leaf 0xda19426845)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x19a32c4684d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x2023c470881)) (.fork (leaf 0x13e26c4781f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ee39c71867)) (.fork (leaf 0x1ea1d432855) (leaf 0x12363f272))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xb8569236)) (leaf 0x1ea2e45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0x1c61cc33863) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1aa2d44a815) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1e61dc39863) (leaf 0x114e22442))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1da3ac568ab)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ba3646a895)) (.fork (leaf 0x1d61bc35863) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xde13c1780f)) (.fork (leaf 0x1d22a453889) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1021f43d86d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xc8589310)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(low h 44 [43, 42, 48, 60, 12, 108] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 2 3 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1822fc5789f)) (.fork (leaf 0xc21642a849) (leaf 0x123896))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e23bc678af)) (.fork (leaf 0x15226444809) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1b42682d) (leaf 0x10760740c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x7a0ec1a833)) (.fork (leaf 0x17a2c4568ab) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1d636c678cb)) (.fork (leaf 0x1ce1a433847) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x10ea1b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1e63ac71863)) (.fork (leaf 0xea1cc2a835) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb4561234)) (leaf 0x1722d459835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ce35c648c7)) (.fork (leaf 0xd619431823) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13625c49883) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xee1d439833) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822c4578ad) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1c2344678c9)) (.fork (leaf 0xf61bc3686b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1322240c809)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d239c54869)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc4d82302)) (leaf 0x1822e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1c631461883)) (.fork (leaf 0xfa1742a81d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x720d412815) (leaf 0x2023c4778b1)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1b23544c859)) (.fork (leaf 0xde19c2782f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x20238440861)) (.fork (leaf 0x1de2fc588af) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ba3344684d)) (.fork (leaf 0xd219c32829) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x6704e)) (.fork (leaf 0x340380600a113c2704c020) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1de39c53867)) (.fork (leaf 0x1ee1dc39837) (leaf 0x126e46274))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xbd5732e4)) (leaf 0x1722dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1d232462889)) (.fork (leaf 0xea1b434865) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1e61cc29833) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1be35c678c7)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ea3544a855)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1762bc568ab) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13f84e))) (.fork (.fork (leaf 0x103153) (leaf 0x121812)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 80 [79, 78, 76, 96, 112, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1161ed)) (.fork (leaf 0x18628c41803) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xfa1b43284d) (leaf 0x106605262))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b63346588b)) (.fork (leaf 0xde1a433827) (leaf 0x12a824))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023e47a8e9)) (.fork (leaf 0x17627c4d893) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e639c718c3)) (.fork (leaf 0xfa1d439835) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb255d2b8)) (leaf 0x1e62dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1131c5)) (.fork (leaf 0xce19431823) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1e638c59873)) (.fork (leaf 0x1a22c448889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021c437831) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd214424809) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1c2344678cd)) (.fork (leaf 0xf21a432829) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1f23a4738c9)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc357f23c)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x2023045f8b1)) (.fork (leaf 0xc21742681d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1de33c5786f)) (.fork (leaf 0x19a2b44688b) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1338b6))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba3346288d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x87)) (.fork (leaf 0x1be27c4781f) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xf21dc33837) (leaf 0x125643274))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xba56d236)) (leaf 0x1ea2f45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1a232463889)) (.fork (leaf 0xd219431825) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1e61ec39863) (leaf 0x1368bc))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1ea3cc5a8b3)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1d61bc3582b) (leaf 0x130830))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d22c454889) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe615429843) (leaf 0xca58d240)) (leaf 0x17a2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 2 7 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1b21642a849) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1de3ac7386f)) (.fork (leaf 0x13623445883) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21bc3384f) (leaf 0x10960b414))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1722dc1c837)) (.fork (leaf 0x17a2b45282d) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d636c6588b)) (.fork (leaf 0x1ce1bc33827) (leaf 0x12b826))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x2023f4768dd)) (.fork (leaf 0x14227c4d81f) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1d239c71867)) (.fork (leaf 0xfa1d432855) (leaf 0x12163b272))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xb6565234)) (leaf 0x1ea2d459835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ae31c61847)) (.fork (leaf 0xd619c31843) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1aa2644a893) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e61d439853) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1de39c578a7)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x1d61b43584b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xba1340e80d)) (.fork (leaf 0x16e2bc53827) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1da3ac718cb)) (.fork (leaf 0x102a03) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xc214426849) (leaf 0xc6d8623e)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 1 6 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xfe17c2781f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x2023c4748d1)) (.fork (leaf 0x19e2bc4780f) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1be3746d8cb)) (.fork (leaf 0x10116f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xde1ac33863)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x19e31c4784f)) (.fork (leaf 0x1d21c434867) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x79072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x104177) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xbf57723a)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x10d197) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x116a2b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13783e))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1da3ac668cb)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xda1ac3284d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xda19416825)) (.fork (leaf 0x1762b4558a3) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x1e23b4758ad)) (.fork (leaf 0x2022043c861) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xce595242)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1822f45a8ad)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd159b244))) (.fork (.fork (leaf 0x760d419813) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x14624c41803) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be35c63897)) (.fork (leaf 0xe21b43282d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1762bc5588b) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1b22e44c889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1d639c718a3)) (.fork (leaf 0xfa1d439865) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb155b2b4)) (leaf 0x1762dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xe619c32863) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x16224446889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1021c437869) (leaf 0x110619430))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023fc4087f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d21c434865) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1021e42c839) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11e88c)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x10c159) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1de39c6786f)) (.fork (leaf 0x1962ac45883) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23646b899)) (.fork (leaf 0x1de1bc35867) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xca15426845) (leaf 0xde19c27847)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da374688cd)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x85)) (.fork (leaf 0x13e25c4781f) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ce38c63867)) (.fork (leaf 0xf21dc39867) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xb956b236)) (leaf 0x1ea2f45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1101c7)) (.fork (leaf 0xe61ac31823) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ae2644b893) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1e61dc39853) (leaf 0x115623444))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x1722dc5a8b3)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1d61ec3786b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x7a0d40e815)) (.fork (leaf 0x1d22a452889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1d638c6586b)) (.fork (leaf 0x1021fc3d877) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x120890)) (leaf 0x17e2f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(bitC h 43 0 5 (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 2 5 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1b21842c855) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1922a444809) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21bc3584f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xee1cc1b833)) (.fork (leaf 0x1da2c45688d) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d633c6588b)) (.fork (leaf 0x1ce19c31827) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x104139) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1d239c718c7)) (.fork (leaf 0xf21d432835) (leaf 0x139842))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xb5563234)) (leaf 0x16a2cc52835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ce33c638c3)) (.fork (leaf 0xe619431823) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xf61d439853) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x17a2d4568a5)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1a233c64851)) (.fork (leaf 0x1d61bc3686b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x19222424809)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1101e9)) (.fork (leaf 0xf61cc3583b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x11f88e)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(inc h 1 4 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1c631c61883)) (.fork (leaf 0x1ba1742681d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x2023c4768d1)) (.fork (leaf 0x19e2bc4788b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x10e1d9)) (.fork (leaf 0x1de1bc3382f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xda1ac32863)) (.fork (leaf 0x1de2c45788f) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1be33c6384f)) (.fork (leaf 0xe21a433849) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x6d05a)) (.fork (leaf 0x1c629c51883) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x11d80a)) (leaf 0x1ee2fc5b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d234464889)) (.fork (leaf 0xea1a432845) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be35c6785f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x118629450))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1ee39c6b8c7)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21b43584d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x14227c1081f)) (.fork (leaf 0x1d62bc568ab) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b816028) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x2022043e879) (leaf 0x13666527e))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xcd593242)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 32, 56, 88] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1822fc5b8af)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1e23bc758cf)) (.fork (leaf 0x15224444809) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xda1942682d) (leaf 0x106e06262))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1b633c658c3)) (.fork (leaf 0xee1a433847) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023e47a8b9)) (.fork (leaf 0x17627c4d88b) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e63ac718c3)) (.fork (leaf 0xea1cc32835) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb355f2bc)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ce324638c3)) (.fork (leaf 0xe61ac32863) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x12e25449883) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11161b434))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1a233c66891)) (.fork (leaf 0x1d21a432849) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23a473869)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc3d802fe)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xba1542681d) (leaf 0x12581a))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x2023c4778ed)) (.fork (leaf 0x15e2444788b) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b235464859)) (.fork (leaf 0x1de1bc3584f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x19a3144684d)) (.fork (leaf 0xf21a433865) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x5602c)) (.fork (leaf 0x1c22844f899) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1de39c638a7)) (.fork (leaf 0xfe1dc39837) (leaf 0x125e44274))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xbc5712e0)) (leaf 0x1ea2d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d232463889)) (.fork (leaf 0xea19431845) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16e27c4b893) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1e61cc31853) (leaf 0x11762726c))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ee3cc5b8b3)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ea3746a855)) (.fork (leaf 0x1d61ac3182b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x4207c0e81b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1021fc3b83f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xcb58f240)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 3 4 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1b21e42c855) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fe3bc758af)) (.fork (leaf 0x13623c45883) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c23646b899)) (.fork (leaf 0xe21bc2782f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xca15422843) (leaf 0x20230440841)) (.fork (leaf 0x17a2b44682d) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a23346584d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1be2844f81f) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1de3a4738a7)) (.fork (leaf 0xfa1d42a835) (leaf 0x12263d272))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x11b806)) (leaf 0x17a2e45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ae33c63847)) (.fork (leaf 0xe619c31843) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa25449815) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1151dd)) (.fork (leaf 0xf61dc39853) (leaf 0x114621440))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1622bc568ab)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xf61bc35863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622a453889) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1da3ac6586b)) (.fork (leaf 0x104a07) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xc758730c)) (leaf 0x1822e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1aa324628c3)) (.fork (leaf 0x1021842f859) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x11018f) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ba36c6589b)) (.fork (leaf 0x10616f) (leaf 0x134838))) (.fork (.fork (leaf 0xb212423809) (leaf 0xf61cc35863)) (.fork (leaf 0x1de2fc5782f) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf21a433829) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x610a212422843084)) (.fork (leaf 0x16a2a4528a3) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1021e43b859) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xc05792f0)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b633c668cb)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1298a2))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x13225c4a889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x2023846e8d9)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1de3ac678cb)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1be3646b8c7)) (.fork (leaf 0xfa1b43584d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xea1941a825)) (.fork (leaf 0x1d62ec568ab) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x20220430841) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xea15429815) (leaf 0xcf597242)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1aa1642a815) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x18622c41803) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b235c63897)) (.fork (leaf 0xe21b43284d) (leaf 0x105603262))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x620bc1682b)) (.fork (leaf 0x1d62bc558a3) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b6334658c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1b22644a889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d639c718c3)) (.fork (leaf 0xf21d439835) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xb0d5a2b2)) (leaf 0x1762dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0xd619c32863) (leaf 0x12689c))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1a224447889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1021c43786d) (leaf 0x110619268))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023f44087d)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21a432829) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1021e434839) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11e80c)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17e2dc5783f)) (.fork (leaf 0x108159) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1de39c678af)) (.fork (leaf 0x19626c45883) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b235c64859)) (.fork (leaf 0xde1ac3382f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xca15424845) (leaf 0xea1942a845)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1a23346284d)) (.fork (leaf 0x398370680ce18823026) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x5)) (.fork (leaf 0x17e27c4d81f) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ea1d432835) (leaf 0x13a844))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xb8d6a236)) (leaf 0x1722d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x10d1c7)) (.fork (leaf 0xe61ac31843) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x16e2644b893) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c237c6d89f)) (.fork (leaf 0xee1cc29833) (leaf 0x11562326a))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1de3ac578ab)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ba3646a855)) (.fork (leaf 0xf61bc3584b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x420740c815)) (.fork (leaf 0x1622a452889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d638c658ab)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe214426811) (leaf 0x120810)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(bitC h 43 0 3 (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 2 4 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xc21642a819) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x19226444809) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c23646b8d5)) (.fork (leaf 0xe21bc35867) (leaf 0x1328b4))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1da2f4588ad) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b633c6588b)) (.fork (leaf 0x1ce1a433827) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x102139) (leaf 0x110a1f)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1ee3a4738e3)) (.fork (leaf 0xf21d432855) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xb4d62234)) (leaf 0x17a2d459835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe619431843) (leaf 0x12789e))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16626c49883) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1358ba))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1be36c4f89b)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e2344678c9)) (.fork (leaf 0xde1b43582b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x15222414809)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11f80e)) (leaf 0x1822e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x19631c61883)) (.fork (leaf 0xfa1742681d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x2023c4768e9)) (.fork (leaf 0x15e27c4788b) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x1de1bc3384f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xd219c32863)) (.fork (leaf 0x17e2c45782f) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x19e32c6384f)) (.fork (leaf 0x1d21a433865) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x6a054)) (.fork (leaf 0x1101a1) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee39c53867)) (.fork (leaf 0xfe1dc33837) (leaf 0x13b846))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xbdd742e6)) (leaf 0x17e2dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b234464889)) (.fork (leaf 0xda1a432825) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be35c6789f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11862926c))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1de39c678c7)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21b435865) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15e2b45588b) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x2022043f879) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x108153) (leaf 0x121892)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(filled h 41 (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1822fc5d8af)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd259d338))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13224444809) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xfa1b43282d) (leaf 0x106605408))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1622b41882d)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d63346588b)) (.fork (leaf 0x1ce1bc34867) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1b627c4d893) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e639c718a3)) (.fork (leaf 0xea1cc32855) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb2d5e2ba)) (leaf 0x1e62dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ae324638c3)) (.fork (leaf 0x1c619c32863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x340580a012223846010) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021c436869) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1de33c5788f)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d21e434865) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x14620c11803)) (.fork (leaf 0x16e2bc548a7) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1f23a4738a9)) (.fork (leaf 0xfa1ec3983b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc357f2fc)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2023045e8b1)) (.fork (leaf 0xfa1742a84d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x114a27)) (.fork (leaf 0x19a2b44888d) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c23646a899)) (.fork (leaf 0xde1ac2782f) (leaf 0x10c611266))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xde1ac2784b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1da3346284d)) (.fork (leaf 0xe21a433865) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x4e01c)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3bc73867)) (.fork (leaf 0xfe1dc39867) (leaf 0x125643484))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xbbd702de)) (leaf 0x1ea2d452835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b232463889)) (.fork (leaf 0xda19431825) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1e61ec39853) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x17e2ec5b8b3)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ea3746a895)) (.fork (leaf 0x1d61ec35863) (leaf 0x1308b0))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d22e454889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1021fc3b85f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe615429813) (leaf 0xcad8e240)) (leaf 0x17a2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(prev h 3 3 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xf21642a819) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x19623445883) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21bc3382f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xca13422843) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1da2b45282d) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d636c6584b)) (.fork (leaf 0x1ce1dc33847) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14227c4781f) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1de3a4738c7)) (.fork (leaf 0xfa1d432835) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xb6d66234)) (leaf 0x1ea2f45c8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ce35c678c7)) (.fork (leaf 0xd619c31823) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x1e61d439833) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee39c5b8a7)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x10e1d1)) (.fork (leaf 0x1d61b43582b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xda1341680d)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1da3ac7186b)) (.fork (leaf 0x10317b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe214426849) (leaf 0xc758723e)) (leaf 0x1f22e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 1 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x19a324628c3)) (.fork (leaf 0x1be17c2781f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be3746d89b)) (.fork (leaf 0x10416f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xa212423809) (leaf 0xee1cc33863)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf21a433849) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2102202402803004)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x106a0b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xbfd782ee)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x19e334658c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x129822))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x110197) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x2023846f8dd)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1378be))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1be36c678cb)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xda1ac3282d) (leaf 0x103e00260))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x15a29416825)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x2022043c841) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xced96242)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x10f1ed)) (.fork (leaf 0x18624c41803) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xe21b42682d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x10210418821) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d636c668cb)) (.fork (leaf 0xde1a433863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1d639c71863)) (.fork (leaf 0xfa1d439855) (leaf 0x138840))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb1d5c2b6)) (leaf 0x1e62ec5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x10f1c5)) (.fork (leaf 0xce19431843) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ee3cc71873)) (.fork (leaf 0x16228448889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1021c437851) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1da3345688d)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1a233c668c9)) (.fork (leaf 0xf21a432849) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x11620c05803)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1e23a473869)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc2d7e23c)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xc21742a81d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1f23646b859)) (.fork (leaf 0xfe1bc3584f) (leaf 0x133836))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xa213c2684b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba3446684d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12c828))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ce38c53867)) (.fork (leaf 0xf21dc39837) (leaf 0x124e42274))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xb9d6c236)) (leaf 0x17a2d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x19231c62889)) (.fork (leaf 0xd219431845) (leaf 0x128820))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3545a875)) (.fork (leaf 0x16e27c4c897) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xf61cc31853) (leaf 0x13683c))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x17a2ec5a8b3)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xba1540e815)) (.fork (leaf 0x1722c454889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1d638c5586b)) (.fork (leaf 0x1021fc3d86f) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xc9d8c240)) (leaf 0x17a2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 2 6 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xf21642a849) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1de3ac738af)) (.fork (leaf 0x11e23445883) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21bc3582f) (leaf 0x10960b264))) (.fork (.fork (leaf 0xca12422843) (leaf 0xf61cc1d833)) (.fork (leaf 0x1da2c45682d) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d636c658c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1d239c718a7)) (.fork (leaf 0xf21d42a835) (leaf 0x1398c2))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xb5d64234)) (leaf 0x16a2cc4a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe61ac33863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16a2644a893) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1e61ec3a873) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x17e2dc578a7)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1a233c48851)) (.fork (leaf 0x1d61b435863) (leaf 0x12f82e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de3b4758cb)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc658523e)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 1 5 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1c632c61883)) (.fork (leaf 0xc217c2781f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x2023c4768b1)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1141d9)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x10de14426))) (.fork (.fork (leaf 0x107147) (leaf 0xea1cc32863)) (.fork (leaf 0x1de2c45782f) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1de33c6384f)) (.fork (leaf 0xe21a433829) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x73066)) (.fork (leaf 0x1662ac51883) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0x128649276))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x11d88a)) (leaf 0x16e29c4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1d236464889)) (.fork (leaf 0xd219422825) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1ba36c668cb)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfa1b435865) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x7a0d416825)) (.fork (leaf 0x15e2b45582b) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0x1e23b4758cd)) (.fork (leaf 0x2022043c871) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb215429815) (leaf 0xcdd94242)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 8 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x123816))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e23bc758af)) (.fork (leaf 0x19224444809) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1da1b43284d) (leaf 0x107607262))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x720dc1a833)) (.fork (leaf 0x1d62ec5588b) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1d633c658c3)) (.fork (leaf 0x1ce1dc34867) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1ea1d439865) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11a804)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ae33c648c7)) (.fork (leaf 0xd619431843) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13625449883) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf61dc3a873) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1be35c4f897)) (.fork (leaf 0x1622bc568a9) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a233c66851)) (.fork (leaf 0x1d21a432829) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x12222408809)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d239c64869)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc4581300)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x19631461883)) (.fork (leaf 0x1ba1742a84d) (leaf 0x12589a))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x2023c4778d1)) (.fork (leaf 0x15e27c4888f) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1bc3384f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xea1cc2a853)) (.fork (leaf 0x1de2c4578a7) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1da3746684d)) (.fork (leaf 0xd219c32849) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x5b036)) (.fork (leaf 0x1822844f821) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1de39c63867)) (.fork (leaf 0xee1cc33837) (leaf 0x126645274))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xbcd722e2)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b232462889)) (.fork (leaf 0xca18c22825) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1be36c6789f)) (.fork (leaf 0x1e61cc31833) (leaf 0x11762744c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1ba354668c5)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1ba3544a855)) (.fork (leaf 0x1d61ec3584b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1021fc3785f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x2a43483905a0ac15029842) (leaf 0xcbd9031e)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 3 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 57, 105] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1b21642a819) (leaf 0x124818))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1de3ac678af)) (.fork (leaf 0x19623c45883) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1c23646b859)) (.fork (leaf 0xfe1bc35867) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xba15426845)) (.fork (leaf 0x1da2f45682d) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1da3346584d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x2023fc60881)) (.fork (leaf 0x13e26c4b81f) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1d239c638a7)) (.fork (leaf 0xea1942a835) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xb7d68236)) (leaf 0x1ea2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ce35c63847)) (.fork (leaf 0xe619c31823) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61ec3b873) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x17a2ec568ab)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xde1ac3182b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1722a453889) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1021f43d875) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xc214426811) (leaf 0xc7d8830e)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 2 2 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1aa334628c3)) (.fork (leaf 0x1021842f851) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee3d479873)) (.fork (leaf 0x14224447889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be36c6589b)) (.fork (leaf 0x10716f) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023c440871)) (.fork (leaf 0x1de2bc4782f) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d21e434867) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2402803004003004)) (.fork (leaf 0x16a2b4528a3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021e43a869) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc0d7a2f2)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d633c668cb)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1722644b889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023846e8d1)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1de3ac738e3)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xda1ac2682d) (leaf 0x131832))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xde19c17827)) (.fork (leaf 0x1d62b45588b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1da3ac668ad)) (.fork (leaf 0x12622c41803) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x122814)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x262c1524443919a231c154443f8baa086c0c682b6887b29d455c443192be259c5624425922a1092215c953129a2b12213c3ed11ee109648c82a888470d5415144218da6262c35c44038e962d643a243ff81fe040415343fd94ce29742bd43f5811629e455743ed956623cc12788f687cb2aac2168075019d0f861f583e905450cce1998ab487ab10ec4a28ab4878f0f241e782a687733d047a84301860236821dbc3011b3d0ed61808d9c87670c046cd40e981d232ca1d8c0e919610ebe0748cae874f03a465643a581d232aa171c2e319490e8e1718ca2873b0b8c650439b85c6327a1c9c2e319390b961728c8687030b94642437785ca320a1bac2e519010dce1728c7e86df0c2461443678612309a1b2c30918490d8e1848c2286c306d4603430386062fda1afc30317e90c161828be886170c145f342e997b20c2c1748bca86970c2c5e34349954a21121a3caa510850d16554867686872aa431d4335954e0cd21a0c95515690cfe55a894316f6251219ecab714ea0cee42d89b486732ad4199c96512810cbe3a58b4b0e910cb634887f6862714b455b83118d9a1d22187c74f0d861ca204ac09505450c36156865b0ca90c1e6d9885f1b690c066ca80011b2d0bf655880450786016c07a42ed931a263c15241a5834a1caa02bc38700ae0e3a172cc7b055e31f2171cc9919360b8636d8ab685b3322457d8c8a836f32d465b817d82fa1bdc55640e9994e0ad465440dd81ba314a005c00b18c6314c0db800b05e60c2463180e9183230a461d800b18ca310c62641b7985a2bcc61740e998a6303c5758c1080170c34074830918560bcc60e8307181a0c0c5fe81b705c20b8c17282ed05b2002c7a78f4d1719002e0058b9a85b30b645d442ed85fa2eca172c2ed17810b8e1728bd085c30b845f041b786022fba074c30905e606d41818305187e31046168c2f1852306460d8c0f18122fdc5f480e905d20b8c5e48bcb178a2ee40db8bb681d32f640748bd2861b310c628430b86162ed41558bb686170b8c5dc4309983e0ac461042f3836a0c1c60541b586120c2c17982e905c62f6c5ee8bd517922f2c5e28bb9036a2eda185c30517d50c261818bf8860f0c1c182830117d90c1e1818bfa860b2f8c0018be486072fc41568bf286030b841798bde85c30b941708bce85cb0bb41728bbe85db0bf41768bb085fb0bf41808f4d1e962e2a180c00b17310bf616c8ba685e70b841748bcc85c30b941708bbc85cb0bb41728bae85db0bb41798f4b1e922e22179c00b172d0bb616c8ba485d30b841718bba85c30b941708bac85cb0b941748f491e8e2e1a174c00b17290b9616c8ba285c70b845d582e305ca3d147a18b8285cb002c5c842e385b22e7a170c2e105c63d1c7a28b8485c7002c5c942e197420b665538b9c80172a8c5c7400980122d1400542d580122d0c00542d380122d0400542cf80122cfc00542cb80122cc4005400780122c740054005800a2b5400342b5800a2b4c00342b1800a2b440034003800a2b3c003400180022b3400142af80022b2c00142ad80022b2400142ab80022b1c00142a995522a9456042a7954e2a8c55f42a5954a2aa455e42a395462a9c55d42a180162a7c004429f952e002a14cca9500150a5e546800a85272a2c005427f9512002a13dca37001509e6519800a84eb25f4005426992f6002a12fc877000d096e43a800684b321cc003425190e2001a127c86f000d092e4368006849321ac003423990d2001a11bc867000d08d641b8002846720cc0014231905e000a117c6eb000d08b6374800684571b9c00342298dca001a112c6e1000d088e36e800684431a0c003421f8d02001a10ac67f000d07de33e800683e7194400141ed8c9a000a0f2c649000d078e321800683bf190400341dd8c4a000a0edc623000507663108002839b187c00141bd8c3a000a0dcc61b000506de30c8002836b185c00141a3800e1854002419f800e184c002419d800e18440024193800e183c0024191800e1834002416b800e182c00241698006182400041678006181c00041658006181400041638006180c000416180061804000415f800617fc000415d801217dc005415b8bde00220acc5ed0011055e2f5800882ab179400441538bc200220a8c5c50011053e2e18008829b1704004414b8b7e00220a4c54b001105162a4800882871514004413f8a860022091c34b000904861a48004823f0d1c002411d868a001208cc3430009045e1a0800482270cfc0024111867a0012077c33b000903b619c800481c70c4c00040e18622000206fc30f000103161868000814b0c2c00040a382d20012050c1670009027e0b28004813b058c002409b82c2001204cc15d0009025e0ac8004812b048c0004093823e0002048c0a50009023e0518004810f02840024083813e0012038c09d000901b604d800480d302640024067812e0012032c09300090186033800080bf0194000405d80c2001202dc05f0009016602e800480af016c002405580b20012029c0570009010602a80048053014c002402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x319c0838aaa860b0d945558c43188e0c1461680af185d0d760fd82f1058506a60d48aac86b70d6c1ae82a28cfb2ae453b87870bc119e642d84488cef2ad44a08b770b6919d6674875719d5135e27c850f142e135a330c4510545189e15588810c6a189a188c74f0621088e20182230ea60aa2329c92b125e2b1202dc05b054d194650b864f93e22de44f446038c062f5a25ec4bd1e29193625e8f1286cb0d9462e45f78bee300a2f8c5f11825192650589f080bb00e402e83888b8309bc13682a7064217041c746458c8a2ada323c24115fa0912322ceef14323bc2321c1350c850dc61b883c706d604d423c86438146090a320ce0707a2382231fcd3d0f9e34fa31dce531236395231ccd3d0fa634fa312c387022e0e22311c76303de0aa400282a68c4335ec17c8d788c3f352c6a68d3d1a7e34c458c8d288c3b381c4678e088c371ee455746199556033c57680cc8a5b14b45588a25156d185e1c7861595b20e2a309c3251565184652d8a571589183e52e8a6115660c9423d460d956a10ac2da460b864a167c23d4609922e244c56246079556035c56c80d28c0b0c942c5847a87af2abc339847482e714ac0b984f087831bec37f82a486cf0b3415c421d843a086c15143618dae1d02184c1390b310bce20c891b15650b961e08ab085c71c3438782a485b3113427c847a836b0aac31340e98e121c0c15240dd955e1b3c3e487bc81b7381c1eb8e088177250455a400b85b2181407482e30606325c172836706c2002c0da82f3061231dc6338c79185a310c06d8c2d18ce2ffc05d8aaa81b7301c60d80dd185a319c06d8c0e81bb30a460b8c27187a313406e8c5e86c30d8461b8c4318950d9e6218367189a31840058c788c0b06dc66042d999aa334c3028cc305b23312302c30319260e8c1d88381836e32fa181c3810c0a0d94630830306ce313a302cc7506ca316c6298c7318d22bd463343658606310c625430585d230ca181c2e906c230e2174c3650c0a181c18183050c060ba2303c5f7180918162f88c148c072f4c0288bd48c03361c0038d888bff37040028dc28bfb2ad46e7889b1ba117ee55a8e8112d639fa2c7cee50a1e3b9a25ec4bd1e22163c78744bd897a2ae22fccf3105aa3cca1b7cf3900123cea1b3c361187a0dbc2f882f318310d861b385f90bee0d822fcc5f1182d17de5ff8aab01023002183c307156d097612e8aae8beb2ad4152888d128117ce55786d710261f02147cd3d051e34fa2f8cc0f011a304224acaaf0dae204c24a45ef85620a9a2f6c6cd0e8d17ae4f88b7d13d5131676284c51d8d17a6170808d0f6e09720f2c7450446079415445e791f22aca0f8c1f11585088e3a082230e890f9e1f383dd054d17960f781a68bc3292c55c426784ce2aba2bcc5791571177e55c8a751302292a2edc72515591706135826d04e20a9c1ec85c1158517660fe81ff0545175e1c78057090611ec090809f054d03be07782a68b8f13d427e8ac28b8b216c487413184da04c412245c387fe0a9c01b80d88b8313d41ed838e8b7f13ec227847a88cb02c405982a288c7119423182a28b7b2ac41e08adf078905460028151029e0d322ddc3c7071116e615c82c316361fda2dbc8f31565126e487849b120d16d64a28ab48b6709b413245af84de0a9a2d5c07f019d16a64968931055116961e383c28b37252455a4599847e2b9412143298b420ca423e43ed95660fb447983270691165e17a859582de115a2c9c717035a2c140d3458792c225b4562405180a218e455845839c56238c716456391060a922b0cab51106250a25ecf0f1e2212f452f8ab28ab71d245a487468aa724a449182a88aa3270c4e48ac48a9f26144c182a4877f0efc558454b99de34122a4cd3d04e634fa2a3c8570a8b243c5a789088a8723ec5594499889a126229fc90f16a2243229ec4cb158514ee17a80fa8a731b4c4da43138a560c4a29bcef9059e3bea29acb13057114ce17880fa8937087c24d453190fa251a297cec51d8e273c4e882a88a530bec07d45258552210447d452392d2112a290cae901e9147e37a89ee8a3738a471e45199d160b2c746450b9e36142a28bc2f501e9144e597857a8a231f0c55743378a820cda25ac4b51e49142e25a8f2288e31bbc36984708a0f26ec55b44f385762c4415b44e3956e26dc5c089ba89af1bf44f844b994ea12e2256c4ad155d1346558852b078112ae54184aa897f1d443a444bd9e1e168478844bb91862d2c46044b990b6241a25bc925158912d678f82d31e4112ce36b89b489631e3c3c682a4895f111452544ad94ee12ae36b87b889531e2c3c482a4894f259448644a58dea27d2251c74116ba1d0a250c8c911962b1219ac335093f217c55b448b89162aba24eca6914e62b1224ccab90402126224dc25f0551109e2138ab2893316342bd4497956a25944a44495955e1e1c53b87b8892727fc37a8a1f10fe27b2248c88713d90f0e1e18ab0891f1e1c55c408d811a19d4557448d85ea0b02245c78708e912262bb8ab8890f0d4c1a782a288470d5c2114485920e09244854475955e29e43dc4471855e1dfc35f86b888d72abc0a0826688c31d9c3b6842488bf0b2410382bc88bb0abc35f86fb0d71116e0fd82c088b3215c483445785822c5c15d444b921a2dd4485444994ea241a223caab00fe0b2406944459312) (ReplayFast.packedGroup 6 0xb6c2d5486986321bda433cab30b2201dc20348658432085c151486395560b6c03986de90c30c7437b485d86360a8c0968455042e21660a3844090972ab428681371093069c58181a8908b073c0e982a6908701fc2034841864a14341c3483b88aa20e62c5857e906f2ab416d812b035120d6018818b0db51f463448376894312843e8844290672ad4418c8990d6d10be4aa842f156508d611982350e2520be7158e34905b0a3411d482b9556035c57386dc905301ec06948259d4a3aea411cea51d6d0ece74d8e770765207672b8e66901f38c472448039c62390a3f8ce0d1c411f9e6f08df6873b37846fe436386c60e723f2cd431aad1f8e6a18d5c8fc317f469646b39a2e34b233dcd171a650e961d28d04836f06dc670463d99923382311c1b719b518866648cda8c0718043108d588c0317fc3018d448bff17f43008d2e8bfb17f42ff8d188bfb0e942fe8d06874b0e4c1d28cf0872706dc1c98cdc836f0dcc0db8cca8057003c00682ab0096121c015406b855a02c403a821100d517e63ae81e70c45177651588488b1f2a4c4ea454195261aca29bca930cf50d2e549863c83f315040fc42958bba0a52174c2e918ae0d2c2fc8c6e86e70ba41b9858f18b112f629b84bc8e871d0c25e47618a6e1d823eec7430ec11f3e7608ed48f873b0c76947c19d823b4a3dfcea11d611ef67508eae8f7739bc1db47b99ca2398a3d7ce4f1cc51eb67288e608f53393c73047a59c5238fa3d1ce031c311e867028e188f3f381470d479b860e37b2180cd6306011e666b283008f2f34ec6a747959a72353a3c9cd3b1aa11db66878d228017002c67e4769801633ea174c76905d230d23b4cc3118910dbe794836e87633c9c1b743a39e523cb21c0cf271e590c0e1818ce486bf0c0c671400b8606002c673430586be3332181c76907020ec41d18305060632523b4c35f19a11d9e1af8cce86df3cac1b744b59e3a12d225ecf0d09791d8678584bc8c9b3c24326474b9e0e193229bcee30a6d1d0e77085368bef3b7c2fb45fb9dba17da2f8ced90be10ede73e83b6876b39ec1da45199cf214642fd8e848a33146474843079b620c1a1d7cdaf075d0e9e6d683a6873b36a41ce43019aee0c021cdcd7307350dd66b8837486c735b41b146219a82180e69586019a2a17fe68185fd99da0e9666c8393836e331a1b9cc6d069506de2fc81b7074a0e4c6468c6b06e506de0db8cb88bf331542c7cc3118890c2e5e2830a87732f0c185436f87720dbc2fc8f3686df0dbc79f43b98772163c2fc8f348b1f0dbc79e45378a6e3bdc2c78eec8a6f14dc78045f78bee3bd42c78eea8bef14dc77f45f18be23bcc2c78ee88be314dc77e43b7876e17ec74443b78a323a521dac3b50bf63a1a1dac5191d250ece1d985fb1d050ece28c8e8e860f0ecc1da83071b7d0ed62ff8dcc876717f46ed43af875e0ecc1838dbc876717fc6e543af8bfa37621d3c3a7075e0c1c6dd43af8bfe37221d3c5fd1bad0e761ce83a7060e36e21d3c5ff1b8d0e762fe8dd486030c041ce86211b090e763008d9287370edc1cd86211b050e6e3008d9086eb0ed41ba86211b010dd63008d8e86c70ecc1b186211afd0d8e3008d8c86bf0d7c1d7830519220e721afc1b719790d2e1a583a707360dd4647434b836e32ea185c3630be217dc1af830b0696180a21dc03d15550c5673a8e73062a39cc2178e74862b0d0455940ef887625d455840d180020e3c02b80ef0629033e555803b01a2033c1c28ae307cd1cfe2c685a3149d16c62d885c5156d04961578183028e049239ec001111a215441c465982f60d9a21ac42d156610d447b4655855a196432a465d855a197432a45ed8e9e17b239dc2ad00e601aa309ca6114ba184c24145e5855a02a4045806a8b672ab401c85e482832abc0a085b28e6f27e450589ee861f0c3c556435986a20d6419c8ab088b70b2422d4421855e1082186c6930ef60c32014c059005203ea39acab512862d4c4a4457d85722c1c15e41ad822e048423f41ab955a06ac57b81ac8aef2ae42be8b170aed148629080f888e3262c23844bb89762ac2053c2b1014d15ee2bd8ab88ae715cc55c47338afa2ae2398c7c1155d1cbe3de8aae8e5b1efc557472b8f762aba394c0071059101e2038ab28e4f000441c4725859e28ea391c9b7156d1c864df8ab68e3b26e455b42d385a62a3a38cc00510f11c4e4da8ab68e2326f455b45e391762ac216ac2d50bc5034e0698aaa8d0f0ac434346ff91f22aca37dc8f515650d1604683448def000418a46ed91ee2aca325c0030c951bae4618ab08dd322f455846e792922ad2372c943156911061578124880b1014559440988122aca205c40b156510362068ab285970b2c22046e3856a1bb2370c2ad00d503360668aaa81af035c55546df819e2aaa36ec0d11555035606a8aaa8db70aac01546d9928e2ad21a6c00506991536167854c836306c455646cf83562ab2031c00300c5069e0d38aac835f06bc55646b9855e1ae2130c261155d098e1318aae84cb099455746b792822ad21dec3bd15611ad63938aac8d5f1c8455646ad8e522ab2354c72315591a6616a8a9a878b0f1455843bb87762ac2004c00915391a165258ab88d07294455c4681949e2ae233fca4d157115d62ba8ab886ef0ab432a4365955a1bd44ff8726860b0ddc1828c7118d2))) (q (q (ReplayFast.packedGroup 6 0x6a22ddc3510b752aee19382d8824f049c13685989553011407c4aa7806e2732552c12f04792a8e00182a895430c942eb4a9f90ae1c9a53dcab5067225942fac8930be91a5e34b8a7b01a90986557826515d2098254ec12b15370b6c11e4a99825e11ea06acaab006e10b406a4a97885a29a2549cab50d6e20cc5494a95942e2a42549c89709612a4644384a4951f27fc4fa433d94460cf22e2c9650b892a3602283be951700dc1534a898d2e29ec06b4a8794ea294a53dc101155529ce6f88ab11c22384c30e8ddd0fcd29c653b86848dbf1b7c03686dc94df33a467581e703de0a9a534c32509f20e1a533c1a901361b3a04ec23d013a0902530c31f071d297e08181051585294609182a6937f206444a460b89f2182a4b5c08700da08ea3ddcaad026e00cc0bc81a8895f2ae453b84ae8d831b042c682d886e726941b947678b22101a3a1c96f0d221ada311c42f01de1b9a1dcc2b505510e961dc8cd7155625ac62186230a9626e41d246458c8a1d0a18ac3150f750ece4df8315076517c632285f08a330c5428c460187721d9a1b1c8f106c50e9e47883a686170ee418586011ab90ebe47883ae8f3723c43cd435f87720d7a182c3b9060906de18583b9036d0c0e1dc83028fc30ee418587e08bff0ee418585fe949f0c2c1dc86228c070ee41858602949b0c2c1dc86011aad292e1dc830b07490e4e1dc830b07250dce1dc830b06e50ba61dc830b05d117f61dc830b0bfa34ca3b6c00b0ed91f7632287dc897b191425e47618c8a1d822fbc6450bed17ee32285fa8f7f26fc3df47bd937e1ef21dac31507690ede18a8e71076d291e4df8e9c948b26fc74f4a3f85e2116a51dcab50d161ada02ac1a900aa06ba51cc181030a0a8a51bc18d031e0a8a51ac5491a9528ce4488ab09463012c15142358f061e144098ab70dae08d41528705039a0d82517caad059a05ec0d44a2d90321c1c3fb4a2b81aa2b5c069421190aa0842514c6fb16de1bb2425caad00760b6c4254a2580621b7a50dc03110e1286669e828d1a7d28461e780370719283e50b8ab694132acc03f859f0809280655c878714f21a124fdc66b121115f6164857c93ef2abc53b86d70e6127be0c382ef057d279e17880ad0579278e18583b9072619d42a549e1885e1b621e5c3cb079a2b0a4efc965129516de03f80810b6d276e44489d592a21b924e6caab0dba2b9406a424580f209bc12249c9826e27222d5caab007610b42d5492f8b3e24ba4e4c03b0a1a06ca4e3cab10c8238524dec4b50e96142c4de49c38b1a081c2cc49bb8e562d9430d476980fe2aaa005c3b90ed2270c66b89c11376002a4e1c35f001527060eb8cc2937f3a5c43b8e988773322409c8c8a86170c2c21d83b8937b3cbc1b749bb860a0c0a336c68b0cda0dda017caab01660b3401786de937319d466249b7955a00bc27d89b5826e06a24d9c6cb0eba1d22127c24f046e24324d8c187031227aa2cbc0ad0b2d26be53b898114a526ae15280e9134f1a3c31981b4934b31a40838c668497092c38840b5816a1b924d0c68b0d1e0a921b2caad0ea61bd41b24999854a153c36a845c930f012c4c34991849e08dc487425984b208e44874987805e1b6a4bfcab914f21a02252c9ff094925f65588a1f0c6e178a4bdc123083e0a9a125c24b0e2525e605082a6865f1d3c365832e92ab29d44aa43d387a60a9a476c2ef11d923a63a782a8843f241c474890f043e0aa24bbced11d663ae241ec83d0e4d24be03f892e92eb34f43eb8d3e85d3310c174496b877200f4185495d9c22256e6f28dfa8ed733a43b58cea80a7034c02986de83af33a40eb8cea919f233c5584955884a151422588510cd20aa24a4c6cd0e2208b43a44947923219a448549459d4e3ae24a1c9ff0a1e150c55641df86c21b5c0ef494199d21d8c67549399a26346a115caaf0d961cc41158748926b0854154492f826e08f2496c3c10d7524ae69e87d91a7d16a672985a91ca924a610f81f70dd9150e09b84808443150c11085b6842320fc393420f841e084415149238406081415148ff8112029a47dcce90eba33aa47cc90f043e241a35dc6bb0d7123d636b8a1706c2077e0ef874882371f1c47a411598d2319c08a811b054d153635c82a483c307842a648f785ea03c247ac7cd158923ce7258e5c91e3368c1938da491df0bd4476c187056d0cc619886f691d32ac4427890f04b21baa45ec8bd084a242a45ecb510cd622f246dc9f913fa2b121b2c36511b32d542ed48d3942e0d82468ceab1d7a3b3a467c85b142a1baa466ca1d0011165e166859691931f2c15448c793fe1bd450b89ec91871bbc37982a49183346c69848bf8cb60dda45ec4250552213c48748bb856e2c1415e48b7955e1b2c3e48730845f08bc11287308a4b2acc21384250cbe1492452cab9040e16442ba417389f605ca1b3c6f50e160d9c55648a389fe00ec1c348a1854a1c140da48958ffa1f5637887f68b43162c2d041b1955a1b3c57c81b08943110c3ea84a09117288c1b04881955a13fc09b888102fe06a2440caad09fe04dc18d887903511c163828701054921e60bb82a28dd30bbc16141e58bc61ba411c81e490ef261c55b4875825605b422048738e0e287c4f4487187122c841c6486f8ffa1bf43fb486d8a222d6c396486b8b2216862d0867e8cc3113c33045ab9556) (ReplayFast.packedGroup 6 0x2f7405682f106ba291425d8b7313aa20cc37280ef085e0bf45ef83c9078e16bc09a8242971f2ac45228ab511220ccc5c784ba97bf0e3c28784db175e27b25eecab50d1e2ee25edcbaf09aa27c25c7ca790f0e263c5298b8f0f6e1ae409c899908f52e3655886b701de0eec5d7852b156e26044f44b73956a22441994ad98eee0ff44d78ab686e32acc1b88981156d0dc655a867114f21e2c5298b8f15622dcc555816505922f6456c8aab16e62f641648887175e18544f8850f06e2221c1c780570bae0f242d78b73171a01e45554ad995b218544ea84bb14892b664f48bae86e32b641b8838a8c2b0b6409a861497b309bc03c8b78971f2ad44b28891171e237c37348f19ad20b7c6b3430391e20c0c5868cde86070c0c67b4b0d99d233ac5868cd697af3b145518ec697ab01fc16d823d161f2c3c11d452d8a5a1c425e9c4f906360e1a43dc17f10f51a36555842d0076186224cc49915711a26344868d05492f4615385af00fa2f3e0368b4f16b2029a5b0c9f316c227a25e6c21d1076110229accc50c7a2ab46798cf503ae335c31042bb8a6a0aea5e5cab306821bb24b6c82112da29fe53f8008979320fc3934af38002059c10e820f15722bcc5574bc781d21d02374c1fb0dd1247628c863b1cb112de48e84b6978b285c47486f50e992f0e55b86d7142e1c4a5e0c07f04792efe21282a9177b21444874bbb903e0d825dccab512d21ada5dbcd3d051234fa578c897113212a215fc2b915e20afa58cc2c905711e5e04e82a68f271e5c3c98d3d1a7e34d46948b191a4d2ed641d858b0aed2ece44c89ea96db0b245a5c2070585291610989e68f7f2ae433f8b6d0d050ede4438b4a874f0edc3df437586ea0e9a1afc35f19ed23c61818cf88f7f29143df43af948a3ab2183c3af11e20c1c6f74bb1875e37aa21dc3af1bd10ed673683b4834b10ec0d24baf942e2ada16fc2df15552cce5998ab4975b058c0af8899165d23fe01088fe894b285c4c084a494e32ae41048a7097570b2449182bc9293252455b433b86762ada421cab30b3e210a582cb0515691d0e3a18ab4939329d455b498785b6272243dc0ab130d084643d821093b7276c55a43678e0e0d9a4ccc4f90a1a143c55686fd0bd51f463bd865b0fa120d61ab88348c5305a44cc43b991aa0f9c46b83b88c4f18a43134aa3899e2a8a514ca291565195e3ba86570cc60dda5d4c7790d7e1be435c4347864e0d1a1a4c327069118f6300863c905320a455540f7811203da5b7c2af054510063ba8b6e811f10040478446974f0be417889bb93762aba133c2e10dae099c1788aae974b226444b82a4974729d434140f381f22bc40794ba18a12140c5614b9f94ba1a025ceca790d012e6e3be867e9733118c37b4b979cd60ed25cac6370e8108ce1528233121d2e4e43b89810ae92e46337844a809b013436d486190c20a8a5c7ca7912152e365bb8aaa9717260455c4b8984960aa25c3c7530e8d2e1653286989707214447a82a896fb2a0c55b46c58d8a1aea5bdc47d090604e428786a896f3081c5bb4b7394ba2dca5bbc2c904812dce3bb8ace96e32664152483b88a611541514839907220ec22982a296df196c580499982ca05843b989988f7b02dc05c82a2815f02bc5554315862a1ef25b2cddd1bc92d8e1c98a4b0a96075c66b4b43968618ec5594b5d92d216d25adc0f715be03ea5acc06500ce09025aacaab00f2181a523ce590a33291c734851896a7008400c85af048201e45554acd959a2ad228bc04f0a2d2d3e0418091048101b60368087048123a63a988e89697226c448838f07962ac25a3c7850f060a925a2c021003e00642d788fe9687394c20f8e54822b008400f811515552cb655a889112de1ada444c52f156d20767038b2d1c110ece40e83b28ac722242b14b419d723a8c7534b3f8d2a1a4c2a74b3b8e1a26144f447d9955e19ac3ec8b398e5a2d5c39747038e06285c4c289f096670a9444b86b68677285419d4b3182ea05e41514a2b94562aaa597ca17165303a44f44071847a01c41214b25955e349c31f8b239a62351a1b9caab18860dca468c5fb148a234258fc035163b074c0d94b1b8642211247fc3ff11fd16be13685ae888f2aac056844696271d3c3658748895712ac5574b1185922aaa583caaf0ce21e2c23a4b05912e1b92580c67106ed2bd60c7800d06ae00c457a4aff80620e1a064cab50d222bfa063c0c7019218941ff461f9a9a187c6938d308ac32ad44a889db0ac20a9215bc2bf15de0ada57fcab512d219da57dc0ef0ced27564ea8ab495ef0c641c84af58546119436d497592ea24ac15446278de6189a579c777095d14f67628ec7098a14f2576caad059a1b3a2facab50bea1ada575c38b163e0e22574c0ef077d2a1e2228a8695cf13e42dd45c189f21702572c0a901560a8a551c4cd156e0a9c4e78aa295c710a4561405d8c4a01741534add948a3aaa0bbcaad02ee2af256bcab50ac21b9444484b089771a5434982a484b3096425d4ad581e22bb40794ad3811a241a568c965120d2b3e53c8a528c2b13e41a883c70c2a175a566c88d0e851026559840d15ce1022565c42f0dc92b2655b872116b21c72563c0450a4102060408aaa957b2ab427f8abc8b8321c401b85c090bf2adc1df83c30a5a217c3894ac18efa29745294abf8f0e29dc5294abd8076)) (q (ReplayFast.packedGroup 6 0x42407b4c3792e625f209ec13d0881052e23d814b08fd26f660f8761137930d64c08ab69867152469340cd80760332618cd491a261aca142c285158530be4c086508e8b18dc50f87448fc71f8c1ba4c2b955a00ec6154c2d930219f2615caad025a06a628681a8985304bc5f34c27902a1dc44374c258a1a0e12611c13717cd30866f8881d1be5307e55b8f17150a3c6230fcd370c3d16862c58ab90b4616845c08680851b0a3414482a6983b04b442c4c1b99fe08246804a35955e34a469a8a3495fb120c57e847e983316bc3234c1780b20a9a60ac0790c8d189e31384b098272b7475e4c11911a224c1524c07939e13e46034aff885a2bfa607c9ff0a3d3036383865084b710b412d4879864a0b620bfc17f10f1302e3f2836295cf0a9c01b8ae698130c942c5848284b700dc1c842398472096c5644c078b160c942268482980b2aac03d842d1455300e178817b059a02b42ea82c2848b04dc122425f889a16342a142498492097c564424585b60912466c971119930065f18c53134a0e4a5ffc72705490496097812486e70dcc5f1cc2d015e30ba128cd1d1a622f8a11bc23704a22b225fec63712e623125fdc43b1bfd23465cb88d08a8713ec2a14bf9826e2f525fbc7790ef60a92141c3c705060f2a11fc135047d2fd60c386e896eb1c3435c45078a0e2dd43884beb955604045f54bf39c0e0f9c7044bf186ea351c6ad4bef9c0e0ee47044b2d93422cb2067caab155a10b401d832514ce033a478c12d08f5020e203808308190dd6478837486c723c41b1439b91e20e6a3ccc8f10f310c06478830097db081c16482be91db17544764beb955600d44154b29943e2ca25f4c04f11ed2f1e0b481650c6e2f1a49ccd4b0c3e18fc49c4be78b3e08f25c3c50f10ee11ea577c631170d27be5418671120d23b64f78aef11d91dbe674876f19d5235e70388d71c112f8e2a48d468b13162416a4be1912618d42f14bdf956a254443e859a97bb24640fb890a87a73b1476389d117ad036e7038e0901b60f4a5eccab515ae1e3425d4b8d82421b0206fcab512a2037a5a9c6310ea61d125a2c42f12a2228a58ccab502c2057c34a8a7a96231d443aa84308b7b001415445318efa26fa036c06d16a9026655782f104c6026412e44d1884a2efc335844a894b0b6427c849c848709b4121449d813e120a1b3c079168906963198bba81c72ac41e384d081bf2ad44b28530814b09c41358ac28083129400080e301be02941f48ab30082069455a856b155e22441998aab015e16f20d2cab50ad615c4557889106662aac1b3849712a225344a9842f0ab212ec4c78a1f10e627d4451850f155a0e1c4fc85d708f62f6456086bf0ffa12743a881a486cf02bc1b3461581122d6a252cab71556129453a8981156201045578ab50ab215ac1f48ab3014a038c58c8b1115822eb45ec8614962315ac0208aaf15562c642528ab714ea260455885650ab215c41f48ab3014a037c071800116220b245f08aad09ae185c241847b07920f3c04f8b53054d2c6605685bc96230ff41b88a52894b2adc55a88870ab212945f08aac95bf2cec25d4a41956a22645ee4999956a221c4a887348eff1c2c37a82bf058e2ab2332c6650ca91b0655883c515be0b922dec2f108bd0dc63bf87810549010602080ad155501062b8856b17be2ad4020837115e226bc55b437186e22dcc55880c501be16f4555856b09160dc435b80ef15562dcc02085710ad6031406f86c100a20eec5d78ab7130227a455f84e916311b064698ab68cbb1b0c3e4874f0dc516f60278b8c89170be4409845e86e32ad42b8856b09162aac1b880af0d2a06f42be845f05f2234c55b448b8002010425489af156d093655582c911d5010655a8041015e15641f48ab314822974000856b0ae2290c5ef8be1155a093405280c501be038c58886930976197455582c9156a190c24585bd17d2013c09c847b00e2143c4cc8bdb0d8116f65588891092e266421788eb12a2175a245ca7910261b44245866b0b792c4602085590ad615c45f08aad049a2aac0578bdf0afa117c17c8a4114f22c4433585bc9623290c2558ab691d72aac07f8b548d830f1c172406580ca2d6a32ec48308fa04e45f345bd956e2f0c50b8311170516962198ae2808315641f48ab314ba15ac2b88a43049a031406f8b731562010433883770cba2aac47583d50b7a04d42d28495156d16960568b11057a181c07f80e50b4916f6164823c80830fa45598ab516e62ac42ac8a4114ba00042b5857114862f7c5f08aad014a031406f80e30082275455a842f15560b242de8be902721b0423d850f0e062ada2dec2a517d604e45f385d701fe02b45aa40418dca0f5444c82a517d204e423d847d0a1e2f6c2de83bb17c601041e480710c860a9a5f5c47b05b2143c5d94be98da21ae25f3c50f09f22ecc55b82a517cb1b5435c49d5956a221c4ea4be385922aaa5f0c0a501c604dc286847a97bf2aac056836686e302bc1b38aaa849b15c42b5824d0dea2ab416382f106e109361268aaa971f1a4c1714ad98eee26ba1b8c70b058602b455542fd956a224424b424d8002038c06f80c5014a0fa42b585710ab215941b88ab305922e3c56c82c917b22ad417e8bd9156a1e244c786d10d7204e4184847b049a143c55b87030c2a136c4438951016a2db217ec2a51132) (ReplayFast.packedGroup 6 0x29325a6cb4d0dfd20d60448ad487bf2ad44b486910b690f6641a8ab4850702941ef83d885030a0c14083ca850b34f469f828f050917e62fc8ce897932cc422b475d99d21d746754af595e22b3a441c01700262f323d2c88317911e66008800f15e90c1e3cc830686030c04183479b8f321e6a25ac3010f350e8e25a83a2870312d41c047138e261e92601c7131c752f863898e3886bf0d7c61d4303860630ea1cdcd6107352c5667a8b1496f702e45bd47e58fca2ae2596cb2d15692ed65da8ab895e7058c57949ab974a26aa387c70f199d2a3e50a8a8e944f31bc55a496d8426300a47fc965156203bc02783be919b2f8455845318d2214c2413ca2712d905b600f88fe815711540b6402b815600aa377c8271199141e2838ab68d8b1bbc3624bdb8a1e2f6a1a1c051068509466528c3082f30944618403382f200ca3f2c59107c215da0e9c0350202074c021806286c71f941b14cd1898e13241ff4ccf8c6a204c4694ccd9d8a3b1c4c989d10935277e4a889de89572abc3c28671102612aa563c101158d228601e80511141332e10680730479332603985e492932adc541894884532adc364850704522dd2663ce5d1c82392a660c32b0ded22fe33888be80df02140374a4d949a0d8a60ecc1d1d8932fe44889e893772abc54188131375317e40982658ee21fda033c25d00ce099261cca7d18bd24d661c8ab6846b1c1c55b8aaf1506204c47a8235126932f66a387e2994b329412843d987b216ba65dce411c8d0dd6046844a86170c2c1ba4cb98b1a20ec2ba4cb792ca233a65ac6091221319e55883c7054e0cac1e1494b92d2252a4a4c94918cd32ce07484570ce22e9a4fdcec70a5e26544fd4cb18b160f845c9473390761cca657c54b0cf519a60ce86688fcb1f842a487e4995b254444386e699572ad44b489a10b6930de5588891186d32a6039883a97872adc541885713062f0a61bcab110b630da61ecaaf150619cc40f89bb8dae26ea29ac5351629194e32986869857384c61e4b9b95720bb45cd4175955a0b340ba8c2a994f1a4c5d24c518e0e3142652cc9f1a8d328e2168e2a978f0f1c1c8497d956225bc4be4af9903e2f1a4b0c3c70c2d02e62418af908f900ce05c8032929b2ad44a689610dcd328617a82c2993f18fc69445ef8c6a153a23fc47f06c5085e7628ec70a5e133c26685ee82db05b410b4b3785f603c2551c3af1d7911fe64587e488f311fc59b847891af37745588df30c821fc246ace071c12235c46a4a7393a22a8a40ecc3d103a29ca64ecdfb1929326e61885491a8d326655a8951110e1b925e3c6d1178d06a6556803b0351325e2878afc991f357c1cd459399e62c520f3c1e70b2529861e48a608bf317e4675465b8cb6323a64ace1118792bb601d8aec8cc701e41e346558cc61952649cab512a212ec19f4acb95960e1a1ecc3d901493246310854a95c7082c10682a29137226c55a4adb87962b8c56d4c8f8eea19b251fc0ad147d307660e8ec6991b152c68e4b87970e27b2645c54b0d6530b66168ab88c9b17c4285c64d0a1532266f38dfa990f384461e8e34990b077c5c44c83851a320600289749863347461847bb955a0b1c3dd49bd95ba3c144de4935926a2ada618cd27164a34c46184c7f9c8e291a63ecd5b06e90d3615383c7069931ee2a58d1d1a6101be03786e098f316bc12349bd9d7a3b3c2fd89bc98ef2ae44c08a7715e2178263ac50f13e125764ae8c3c95b70e3c56d838c98e7163409b850d107611ea301c60306c52e264a48b8898e314341754c1d899a133c153483589762dca024c049015620d2547c9810dfa2a3a10bc21718392b6652e8ad8805700c40154c6f92ca22442cd458985ba10cc2c4435d815a0b241ae4c6d8da62ea254cc58d1531252e4a88887129529965328a6315891f4633787d098d7260453a8ac08fe31f9c3f8483f907e2a7a634c1bd0a9d319e55b8a8317062f0a632c7730eea0a92334c16b084a19a42914c63923228a2630caab0c2e181c09083fe97372ae452e8b9a98bf206c0044c5d840e07ec5388aae909b04bc220483d909a20f2547c87f151d316e36886b8989b146c6264c5986220aa4317822298af21442a249fb923227ea62acab70d9a27442834c5190261fda627c80d1042236a38cc9cf0e3131363d483149893335c624495d9be62ac46ee864112b930e642d8c389893293c6244c4b8c6a06d249ac22b0be6092c49a861a9893152c4dc8b628ebb1d743b182a8851b34f41468d3e988f0ac41544c45826e2f8a01fc7170e8900b6016803e8db72adc36d82a49883273c15448d591aa0aa261fc6731506241a3a5c74b0a15307e55c85810b4e15ea60dc5810b0a2b0a5f1c5a308f52d8e60d8be316c50e965f18c1b0749278e60d8be313c51fc670e87f086172f8c60d830a8f4b38743d2451b9c3a146a0dbcbe3036d1f865f18c1b0fc117fe5f18c1b0bfd293e5f18a4e8c072f8c60d8602949b2f8c60d8a4c94972f8c60d8a4a87272f8c1c942e997c60ba22a5cc1b0a9517f660d8be30bf91db660d876c8017306c0058d0f1a4912d660f84b48a17307c2854c3d9c3a389261dcc1b1a192c5660d8d088e27387471346db8a9e1b54389403f807e1b6a399cab90e662c542ba48c98f922322019c033005504b6096844098732a0c5e142eb826e163423d410985d6)))) (q (q (ReplayFast.packedGroup 6 0x28d469b893897930b345e440cd95560b340664c17995a2ad212ec2e10dae097259bcab112ca224442d85e2966b0c942074b2b86e6180466f85931a3a17f4128830a9593023448545ff8bfe318a537c08b166d276e0398a9a9393314c4d28a4e8dc32ac41de8b2b078501de00683e100ee1b824dac969136926de5378675155903c604686a701e125ce3c38684836306c45338c1692c32ae453a86848afb08142be424b84962ab2473caad05b626da346cab110b625cc2f14683957217544524679859207ec4f34451955601fc16d868c873f0cfc373888d09750c2e1b9860119be164c310854b1936344c2ff830b18661f8a143ca3706b9011e1a8804681bf1a4413240479a0a011c5b58ab6808f3414023852b1a46013c4b082f5073e21dc2278451166a2adc555867d155e2ae457280df0c2a29d430b83c70bc21a0c09a826d04120a1a1cfcaab156e341455c8d2312c20bd40278ab5008e14ac06f84f90c2e239c4b2839f19ce19e2473c52b1a0a348c027896115720bd455b89c901be011c27c861715fa29d44738d0512c22adc0778d0e91cf0eec24f8397099e260456440df957229d455a89db12a22bec06f8ad707762b5467b846f093e023447383769393341455c8aaf156e260433e49619a46341455c8ab5008e02bc34986951556272443b8b35156e19f455782fb0c2a11bc53a820909621a0c42b85a30f4a1b244b049c9956a2aac34a8693015e348c6828ab9008e13e469682fb0c2a272455a86950d262ae46958ab69393185c1e3813517c627242228ab69a5b341455a8aaf0d2a2ae434982ed140134ae222846f0962215c3d24d2580e6035a691cab50d2234144b48d0f156d277e43e89de9a331b244ac4a9b826e2a6a237cab9088a11ba68aca7315f913260978598893b13042638a5e810b0ffc153808516b511b624e847a829f3454151414d8992053c0a684c707fe11b41534d17888a2f9268acae315ca01ba682c5d50a5611340c38d049a23023448448b5893e22d41dd4663826a198a682c4f909e120b603c882c969b2d3455a4265902a0992613c691184d272655c86831391315e28d87a889eb13d42e4c3cd0c2d13f62e484fc90f703bc05d428187920f3c140480190f60a8a34cc8010d310a1e2d1859885030a1c1404bcf99ce24225cfc7530d69239e4738908973b109462b82a88dab1b545d445c78796171c1c7404786a2011a5b5cab90efa297467b49598b5e2f3c153446f94ea1782236c079014d049655c87871739011e5558b6b1a0a2ae455b8a75173e0c8418d812510ee1144236846f0d06178410486c90b3216bc0238d1100922b941ff8d15054504966828ab716d60c6c1908ab914ea2e7c4ac81251a2e341455b8ab50d2225a46874d17809e0bec0248ae50546022c294810107fe16bc364846b0f0e1cfa68ac08b0a51344629582090b3216bc02386c904de0f1c5918a750a8a237c55a8b5d8d222d72687cab91526177a4acc2090bbd1a664ac8698973f2ae43be8b9e9a1b246c1b3469994b21a6261acac3014a0b5c1204bbd813e08ea5b5cd0515722abc53c87870d0a30d209dc1290276220a200c69308012d366088332906b2ad44b486910ced1cbe29284251699062e53a8bbc8307062c0c146b98d7204e4240436d86d60db44e6428785160a1c1534397872e20d41e342cb820a0b2a395c72b0e5e2dac5574d0b841a1cea684c673084a21445418910822f03b408b82e4979f01e45e74d078cde241a682c44d06a217542958187164213c2591c49f10b60b922c4cd1b164631f227ec4fd0b11340e31e86750b2534062228a9e99f317540568cf899f704d42cc80a30901185607f86148d9309b467d46bb8d921aea67fc0ed022e1b0267ec3ff0c0d060e0c182a299f704d42cc4cf9830e0bd45b642119312084267bc681170219fa07bc0ff01ed33d66a3839a99e721dc4f44cf18fea27a2677c071054d21b64368aae993b2d3c1534c819556310c60048bb841222ea594ce150e25293652687e116512e1e30e8ddc965318fc6054aed95da2ab2592cb8713d127de55b898113ed17be44885ef165108be5578ab70dae077c30d822f0e6127de5578ab714ee1b5c25689f703be08be10a822e950324ac50c85f8945f2ab427d8137145d25d649c89751282164a4bacd4b190225d24dac673121520865588df30c823272004c96715022084004424b85b626d2117c711049608bc15449759a9624e450c8b24874725d4001828c86df0e8c1b7494b8d22252a676c445157d339e0468ad499bb2d0c1d94c9f950e1a4c2da47c9955e204c3b887c898c71f8c64f830a97130e6c1834b518cbe318a536c207015a337245bcbb11bfd086610c85e48f932abc36587c9116d1d6655b86d703be1d645368b888a9b1c142a6451196a214423acc6d703be1d243ac82a899cb1c14152863510260d82671ca67054d0ec605788ea87030e041d84ca18d9a1c8a592ca6f0b251ef63de8ca0916f14445a888b68eb72c9463e47598eb21d6c5624ce18cbe19ac3434cdd859a05bc6504cdb85d2188266cce1517c13356720880299a7164403f824097bf2f7c55a491d901e2472016c02d05452f7e4b28bde999f02343e24ca5808a018a64dcd131a3619ec64d4c6f9c9a39720f5cce903d633aa61dc2af09752f3634989de949b344c2ff8c0b1866) (q (ReplayFast.packedGroup 6 0x1f842a487e29b4b22445d28c6716dd368e4108e3488d709b42354927924e3952121c135048515be448856e9b432ab409b81a89b3f2adc4e884829b3b1c1c6cdca1713d136660568aaa9afb27fc6be4d978a1e13e44f84d959ae62ada33fc5a30b1619fa420c42d007621026c9c4f90a5613c26c8c6171555363e22284b699830c5c6604b1d80722c726c6cab9130206ba6c5c07100a936262c68aa49b0f0d041c3413d956a224465f4129825204f20dac8990369316e4618c5a85a30bd40c380ad05a20b0a534c961156d110e53484f9006201ec2214b5f863e0e32357cb5f0d5d348e18d8d229b0b02bc35b4731825e005c571858d00e1025604a8aac842b1cc410a861a9b070aac4914d818b46163467b4ca18c5e1d4c20149d193a23282670c8c9084a33841544d7f930620fa6bec8871ae535ee17c82f511e935e63358919122135de55b8a8310b61c8a059c7fd167e3142026c0b3006201326bac2010b3135ce37e8d0487c719cc54183e293e727cc1e08d51113234124f9c983112e27ca6a8c3c10a9e27c228fc4f9142e147a6a2cab90b5a2ae42e882130af5311e3b58c47136d350e04083769a83224437a8a1f164934ae4c08a1713e1345e37a8a1713e1016e36f805b10e133466688a5e85ab0b4416a451f8a1a143c28f8aac980b2aac07f8c049757287c5a94b6992ca305a5a5c425109e353a53dc44512c1255e5578a83045d253e03f8d5a805f00bc1f048ef956e23bc2ea80af02f60bd45a548ef91de2ad2096c2a30cc204b2477c7f30d262ae434a844512c1232e0e781330365231618e85be9117226c43e84ff00761892413c32305e610123a3ca1706211ce628784f91a0907660ec816102be29ea2b7c98109c728544f444438cc22a82116c2090add07661168893055602bc34a81bd03b20bf42178442896f29d40d78b690d0912861648923058111d617c82f51115110e555885b12ca260450a8b3713d227d4462835107a214041c48617006e0c94190831b1566248c6818aaf15b2093415384431a2e13ac2d18cfa888723bc44582f9175508b650a89651a5635045578b191126216c53a815f02c2350c53d86e7037a255c4a788c5045a232c42d896502f6061c556888b0bda209c6a2422d845a002455786d7155611d455789650e72232c42d8a75101a2b1425b84431396138a116c96510b6231446586e712ae29d444588270dae20343a384b7088608b42714475955e02b453a82c9091a082439884750cd612826a2c80d088612de33584b71221350e4b281d9106534ae4c08833142a34aa6a0c965142a35045558b191a0535064c088331a5707643274d178baa06ba66ac51919aa396a2b7c56f0d09340e33c8b09147d28ae35b86e7015e10bc5154b4b858e2d2a680ca85150612645574cc9864e0baa515caab07fe28ac153492f85b624ba624c3731891278e4f18b6315592a165428ab697972f2c1938386925715244958aae8e7f163439f8ab8961702346a2435f86be33a41818305198a330c5858cea8d632aac08386b083eb2ab43ab81f4940b143c50245c786a2171a65ccd4115611ae637c86b88bff17fc1854b2b82c234aa1cbc399072d1cbe3978ab28d8f05943634a4b94962caa026c011009930e60b08d169747292c6a8439f873e2ad25a8ccb915712ce60b38d00841b113443b8a0f181d01de106807694431ff46a144f586a213d209dc00f0275280e5a88ab29107288461c4573801e220a289cab90a2615ca380cb39155d08661f5821888431c042104511955e144439840f185f203c234cca030d3122d607788b483ff07fc66448379a0614d20d7cba31571007600e8019136d0386011801f136d025601d883680ab120402a81ae804f0384013809490932124556405789f2015a1dac3b51cb2396c31d8e2d100524b64968ab292e725cc55c4d71975e27c2624cc49192135be19085d695c32ac41e18ae1078933de67b8ab892f329d448745398a722ada02ac05512f135b65598325108535ae5a785c2925b0c64203482981fe20a2363c6c7125935a618e847c9acf26046b04cbf956a1a444b780ba9607285459f8cbe84972ab416d813704962c0c0d34d059a0a27b2355c1070d552bb655684ff15d92e665cc82a2843301d410c4d6592ca29d442d88f89ac72abc08d877110d9358650a889116c121660fd8181025e21626afc5930cea14d2648ccd7155a330c33a8c909abb1bf45564bc1859216441038bc09ab7081c2c8809c8a73261450b8538924f247c4938ac48cdb1e2c3364bfd94462ff267fcab119fe0f2430b4a91942e26045484d598c7638b204bcaaf0b5e0a9c2cc809704c110863c684209aaf10944874d55955600dc08086dc84a3094464d4d51965631f26a7c9650a7d351e18d82d89a8b259425c4ad395a603ea6a1c2df0ed208f26a0c6c1077e011402582a706560a8a69dc42f067d116619284a487c725a422c43db955610b4018861883c311dc0f0428384da09bc14183db07c60a9a69cc0510bc534de34a86930e7b111439e82a4945701ec515480186b62002699c4fb11e134be04185d69037202c40d86089a5b0b843a34d2b8da61532691c1370b7d343e2488d0596fe27aa673c07d169e103a066c341019932b655a8ba50e691656166859498c721dc5b08a17156d1dce3b98c5a809b28e40264c339a36) (ReplayFast.packedGroup 6 0x2acc2c582df0ffa1da44148827080e014c2b8879686db07cc1524309955a2ad40a182991a6e163409b8aba85ff1b3410f429993161b4c19e421f83c6087a13fca2316a60c4415441439302050c55888731569053607a80ef15a5050e0a6884b028508d61058a9c829b26040a686fd046a2eba13cc455153108d64f48ca7156908a62d18db4829b285c0a641db82b60f820a6c70d0f1a050c4c0810914ea02bc4f489f11136081c55a8b03029a294a0adc32515fd05362d1850f055e108409c8539093e0534026883a829b183c23d8cfb06360c841ff82a306da00ac0e586c08287053462982e90c020c0c00589a513023b5c0848e4114ea02bc66b8d9d181a285c3838cdf1136076c1038ddd13e2357c55a850f1a421a4c5818ba5127e24f43c98c4315a20abc3c686d30842399417f8d1d02720a6430f8ea30f3614e424f8851028615a4759823504521c4413f827902b6119c26786171b5e0f1a0adcec513a611e42c78325140e2acc7158a050c7631ac38d86751a26326c661850a8287168c44d8a171302183c23d84810b3233ec18d832107fe0a8c1b6804b14361b041e184290866056c0a180a504690bfe64f8ab4829b1a4455a4109956a1f5c559869114ea0ab434a84451582153400a800d15c601cc2f285591bd62ab439b856d015e20f4077896515622b1c18482ad088a36745638015001a2b8c03985e50ab21b242b6808b167220fc193851f021213f41a884f5090610a430b814d079230d417f808482132b1c6ce851f09fa0d4424185d70c2e053407b810905fe0f2a184c4b109761b4c2108139061216bc35c850f1b8d20f600a800d0fae2acc53a82ad0d2a11145608ae300e615342f285591bd62ab436487370ada166c1a08951107a1f5c5598a75055a1a5439b859b0b8a37b446e8a870f1a34da41ec83d15621a54222878d1856367428f86d308422b9c09c86b8907b12ec42b8b3911ba25e23e9c04f14dd1cde53a87d70d2a15341568ba5002a003455982ad088a2b0457180730bca156421081390592332a0cec19d02d613422a6c7d7156629d41568695088a2b045578787157e168c6f58aad1b7e15346df82ad0d2a11143eb8ab3155e2afc2d18a75158237ac5568a5914aa1e1c00a800d15c601cc34880af107a03bc4b28ab1009e011c39b880911ee02345bb87d310d920f66df82ad0d2a11143eb8ab3155e2afc2d18a75158237ac5568a5914aa1e1c00a800d15c601cc6f68ab1008e2d845098a0b1bd2166c40488df12f22ddc4d687d30a21153640984950de21b5c685866b0272153441e88e9142e1d226f6c5c511be166a6dfc7d7156629d434a8aaf055a111455f85a315821e1c68581391b7d342e1648cca8faf003400983e1015e1f5c6854deb802a003457189da8c9327e432447378dfa1cdc4f48a131bd32ad421584310b35358e4048d629bc7028c2cc4ce594463392096c17f02591ae635c8de1823a11ea6efc04715651ca64028728947b107c202490b8b4628f4202841f1215376e202897b121537660108019059216bc03c81fb0c8d36be05682f10c29229655c83e1114911d631a8475155602b46d74dd7815a2b1a671caad063e13fc6714d6d807a00ec3544c478ce625a448348218fe62b5a3fcc7710ff2311a0f1c1e30bc51a1e32f87cb12321a1a40ec821103a32524bfc20903f625fc5574be780fe2f9a299c0ad07fe14ca615c0af04991f9e64a8c2b18421f9a496c92d156527de559842d1ad91b4655b8a1713ed0f5e557881f0da20f5a6eac015063631ca35ac13908f91abe35786b49ba70c0c1b98600944b2aac03f842d059228926e8c351030e364a098c2db02612d5e53c84a90d092bbe5a98b5715dd100e5428a750a2507760ee81cd08051f5e046808b092909ce3eb8273155d373e6f98ab10c821e8a622c321054d24b6216892c8e77248c39d46ed8bce1bb41938c4498bb05bc24649a793023172384c7091132269a519c21d0baa19624beca3312f9373666b86751589372e6198c8e967b28d449c8d3506ba349a2bcc579167a1222253c08d094d37264b78a3a97a300640108bd098933124359450b873617fc2854dc78e0e285c4fa4dc590ae2ffa568cc53155626941d248cd9562216c51188cc924f249c729486790b62b423d0cab307d6219a3cfc79f0f4230846ff4bfd90b62ff26e1c3730c41370619386fe98eb285c3838c74958b337c2c9429f90ee27d45074293853e09d41498ac49b7f225c5958ba49b7b2e942a78d9c8def0d5437b4dbb8b3e1b223eac8130fa936e61ab8afe80b71b74312805a9b6f26046064db594ea294a6d9c757155936c60fd8daf85920af20d8c6dd0dbe06c25bfc7ef0d6d1c7655b871d16fe1c8a6d6ca1f112227b26d5cd351a951976365865c9b4702b45554c4790121fda4e3c76f188d180e68985490c05228e058846508460c6445147b9956a10bc2da45f18a1e34aa28cc4b71571142e6f98bb11bfe1e7c4e3851b17c2392c3dc83150f8239745cb8add1d7a3b3c2fd84bd0702142c2f88ecb1d723a9c28c8e591b46391a375c50f09fe27c20f1c1e30dd52326339896909091f1615488c90cd61f1243ac14710e92d7e1e48b5e925b2acc03f85911259036e5588df301b61e8a439c89110e536a655c878d12c1369e55c878f0bbd368e6f28da28fc721dc4b08ab68fc3))) (q (q (ReplayFast.packedGroup 6 0x18041818cc3198a1bf40738ab503a209d41b986010606002c08b8285156a09d40738cc302de36641b986010606002c16681cf1a421e4c3cd81a114690a1668985491a3e1e4c3cd8d4b1a6a34a46168ab683a32abc69381f70f0e1e6c1588d5f1026310c16c832d0e3e34ac55b41cf8c0233146af853118860b620e0c50d1195039e13a83730c020c0c55c8117155e349c0fb879b05622ad455c8d990c020c0c6628d5f0646344c68f8d351a96070455981cf15622edc50c83c7051e3664661803b0fd6310c16c804f14da17442e580e71562013c5db8a19078e10a41a082850a3a0f541df40e7939a039c0e88a5e839f331469e8d3f0fb618e462182d90d2231443c18785174a073c05d42b19a4234d449c41d59636261a0e8c51d077d07062d58cc2822f09d4558818b05de2ac46cc8cc302de0b3410982c30b96174455a8cc5156e35f4158850d026e261c2c68073163e070c0e081d503a2091c13885af022e2b6a0e7c97112c6236c6ca41a1998a1ff43b88cc30faa16ac1d88ab3130e2ad46628cc31562070c0e781a1108a0f1c67f88ff182d0c8e3fe83178ee2314462182df8d220b6662989a5036d09d61b986010606002c6618cc51aa612d43c98d211b9a05bc13a42b190ba31ca14bc3ff01b109d66a984b5046302b40fb82f108b5062e1b983530066062a110cd1f0f2507de6938aaf00161e543c9863f1a26347a0c5c6010606002c0068cc3106e34843c9879b0c3e01346488d1c83071abc556414990b625e20a1cba513e904263348b9c81f30f9c6124077802601da06ac6d30679025e04b8aaa818f223c54f4097812e1a4455a40978286031c53a8183156a1a4c34a8445012e2acc2c580d5054a12c4595813910f1035642b8a9f127e23e204bca750286025c55880c70212062c0c180af01f22ad43498695088a0ac42268ac10b1a0804364822103ee03540578a750212050c04b80c71562062c07c8183156a1a4c34a84451582163422682b104021b2411081f717f22ab437889190baa0c8c118893f11f208cc225849f10ae1e3459586d3011a04e435c847d02922e3206ac07f07fe03541534231888a113454f859b054a12c407782af16561b4c09c847d099a044c2968274844310bc4a88ae709f235ba0fbc0af14ea050c04b80c7156203e40c18ab50d261a542228ac10b1a08043648919089a0ac411086ff148602040fb8bdd153624240778aad10ae2b1c15282a716561b4c09c84f90d7108a65ee86fe831708c455a4183956a050c27c8183155a1a54349844501f2031c0a1818b02d205ca0c5c445089a0a942588b2b0da611c411481391aea12041378a73142e141a0b9c69302e5060e34a8693088a03e40638143012e2ac40848a75142e060c40082af02e5060e27d8445089a000415284b116561b4c543822902721c4446285bf09022acc18b8a7314ba00642d78d7482e712ec5d28a9e81f3031c0a1844d012e2ac42ea810914ea2abc25584950f0e1b5c409866b0be62ad434a8ced088a0a5c11882d902e61bc422685d5142e0c9418d8ab301f229640c189150e922c440c5417390261b5c5588aad02e6285c3838c8485b3031c55a8aaf0956050c34a8ced0b4611143c382df02d22cac09c82d885bf1a5425d8dc50d262e92118c69511360d6c59c8c3a830723a43788047142e1d22063cab50306031c3498695088a0c9c0a1844d06521a4c34a8445028608c40b4878d165608a409c8aba8463050c0848097156208c43838a7513221a4c34a8445015e12ec2b1800110ae1e9440088f9155a23a44ff82df0b350ca64bc8857097612c45958229027211ec27d8a951559052627b8149175e14ac29384d319a22d6c17c835d045d0b7e5568327085e22a416f85da846329d44c886930d2a11141938143089a025c5588109055e005c25d856310ae1e9447c8ab30b1608c455686f111d2082c54c812f0a0228842ed88a90b350c261588c1c85330804364427595620eec0258298846334cc4004183927e031c3498695088a22ac6e340f986a2060c6c940c78d261a5422283270286113404b8ab10baa042453a80af09f20d4430b83cf079208c407780c704520c2416c84a502720ffc13a800110ae242404680f900960e84151809309e109d621084ba846308c404b8ab1064e050c1a884f90c2e0f3c084842f12760e1c0188329064e13e422688dd1566162c13a432992f2127c42b84bb055e0a62118c09715620c9c0a1835109f2185c1e483cf0e0e1a54349810906520c2425882310b350ca653a89910d261a542228327089a25e42258857097612c4114834905b212944238139054e14dc61c82b10689031e104877d0f0e12c455780010b1a16bc68c86c91aea031c0978a310a410c2627c8445064e1134543822911ca2acc216827485330a8c0208b9884eb2acc2528c09088625ec202409794ea0a6455a89650b8a34dc1cf842f078602bc1848ab514ea171414c8d3712ca0e7c21788dd156609d44c88d650d262c640a180970efa2a1c52b832907ee24cc49b85dd151e0d1a1e1c8dd064e210a194c8dd1566162c193844d104e101420f8459054e0ffc06a40978ae2159455a8a750b8a0a6469b8965073e2374559858b085e0c9c3498b19088a050c22680af00fe2824413841f0786006c09a80970b322afc051832887870a9c1ff80d485bf) (ReplayFast.packedGroup 6 0x354c1428d210602323c33c82648343323c180413d9b960c02064c0c901ce37740d086f1156a04f40d985d5096e2ada0d9c0e71bba03240d086f1156a04f43be81b30efa29746da8ab683672acc4fb81d1040e0fac02081b283a3258455b413d93fe04f20d9c7fd0efa0b240568287146e2adc55781d10b7106861b981a1147e2abc6938d53059203240568601060608c41808c8f056220dc6e68cc3091a165c5388ab6834303240738ddd02fa0dcc0d986010606354c681817b030e07dc6488dcd03420c020d9c9ff027a2ad20d0c347191d04f644389ea822b1eac35440c981920dcc29a40c98192354c66283050606039c6ee82851a420c0464782651a0602b4178845b0e1630bc55b40c981922ad46628305060607dc6938aaf155a00ec0738ddd06e6143429a82b1060e0e6c618824b08a22b44559869113a903260738ddd019204545588daf198a0c141818c5305d214d41428aad134a039c6ee81a102de310c09e8ad119ae2acc1a38d1d14ba0c1c501839b0bf217f412841a1955a0b346d0413d88a22ab208acaad022a00ec517411581ce37743838a1f10fe193c4f6898f131a22bc55a84bb067d039e0738115034212d43cd8d53198a0c1418183730a6a0d1c425813d15a1068608a8cc5060a0c0c14283730a69045608a830306e61802092caaf1a5215243ca411581ce002c08a80e71a2606cc68982df096a1e6c6a981d501ce2ad44b28d1305be12d46a983450f360ca413a87fd0de20cb409280ad15721dc416485a314ba2acc27c8325085a01fc0d08613080a11b453c86850246170c1d8890b0f661fda0eacd27062e0ac20d9caaf051e12d43cd8d53022e34840d98373069106ce55c8323156a224437e835b05d2180441b8dcd198636b4631816f0a1e0bac6cc89870642093442241159a3e1e4c25a879b18662ad46a98117022a045c0d983a105d2180411041b3956a22446a986fd022e06cc55a88910dfa0c5c1b98601106e37346618dad18c605bc28782eb1bb207520d9cd271a6a352c50c83a105d2180441b8dcd198636b4631816f0a1e0754175411595720e9455a82c9022a2ad41648c530d2225bc05687b906e6180441b8dcd198605ec65f88eb111621144c3411585d2180441b8d5f1b9a330c0c3803b09fe23bc62182d9036e25bc08a87b9197e222c09b81b2874b0dcc37e8787106e330c4398dad131a263c38f84bb18a106ce42281b287432ad44488d5318a61a444b786b6873f0ba4300435b956a2244629869112de1ada1a4c6011abe0d2462182d8869314c455a431786e61ff43008d5f062e2ad2196c187059217546cc86e886532ad41948ab504ea14c4690832c86532ae46138c53064625b41748d2119220ca21a3cd2106510d1616f84b51aa6039c55a896511221bf435b8b03156d0cb656883299a3a187a16fc2c91a260a140fb81fb06520b7c55a4329815a0ca462e8cc306e620da194cdcd06e61802191ccf912da3734661830485bf18fc6138c5305d218046af830300161e4c3ca8d1f1a52344c409877118860b7c44a42758ee21ff413a8373106e330c47787d484eb37341b9860081cf039c55a4117955e34a42a48daa81cf039c182830304ea039c18283030016045c6898d1f0f261e6c6198373106d09d65578d29051e15243cd8d4b1a6a34841b9883684cb2abc693863f1b55093e07f807b01b1088667c8cd71b9a337c556897512da349c69a41cf9566093c48a86fe822f073c5568117134a039c1828303184e314c1748837050a34843cd861f1a3a310c4f1421d8ee2059437c86bf1871074634a869303a2111436a420f8ffa1dc43ea847103a31e1c53b84bb012e262434241cf8592269455881171b32039c182830306e620dc1428d210f36187c68e8707188616ac4758b631566314c3488c2704ca1fe43ce87ff0f4e212c66b86210a9633a467580e10bf226dc3b283c70cce073c4b8869d0ca5073e05d889b110e14340c5c3210c2d045e07383050606354c25a828506e620da073cab101ce0d3c08b8cc51986062c55a889b06e618046af8c4305b21a444b480ba8317083c11089a5039e062c69082850f36187c1588c331a3a349c6898ab506a2309c629834f157208746cc889b0076318c1d28875090e07443e9420f86520c0c1b98600822f0c8c6a984b5031607dc107828519860b3466280ad18ba37341b9860081cf33141b986010606002c13a832d04ea039c5588d99008e045c559432d9b9a34843c9879b146a30cc30f8d131a3a2ad43b88cc50ffa31443488ad086470c0c1b98600851f34a4557800b0a921e52110c30306e618020e8c62310c5073e19181cf068a2abc1478d13001608841478d130a92352c62183730c02357c16c81d11a3e0cb2110c2210f350d161a283730c010d166e681d703a2164c62182d8865b34a469a428f956a0dcc3008d5f0a62310c16c41cf865a2ad40e781d118a60a3c3c3816f0a1a314c1748601060634841588b3d1a4e36bc09b8987108a29e4190873f08f621dc2b48a00851f0ba43cd8601051d0cb619183299a420a1451a879a86470c0c1b98600851f0c0c142c00b1a421e4a0e8c78706a22ad444d86fd102a0cb438f8d05156d073e66b835f001634843c9879b146a30cc30f8d131a3a309c56841a1801634843c9879b146a1e1c3f141178b56330a073c27506e6)) (q (ReplayFast.packedGroup 6 0x3c0c3b0474b9e061d2a442cf050fb91dbe78287608de73c143a542698d6e09a4372437781020dda23ac6f308e903de30a80f685430a843b7487f9b8a0a92171c54f05c50ca63bc83288f4b1e9455c41c182de07023f0c7e11565026604c8aae8e1b113438646f98df22aca259c4b3156d21e60b2816918b50b462e682d087ef0ec41fb40d581aa2ada147c193051d0136006804c8fab1f5441443b186e60ec207bc0f701f603bc69c47e398a6330c1748c430fc51596532856480870404021814c8bc72ac450a8b6118d2178a2e1c0730b85164e100858d18f106de0db859290eb285c38389f090e710045d2486d8a361eb2389c50d0e251ba63748ab0908b1a440578614908714d4206476f9ac62aba3b5c3251b71049600581248d0f1a1c60545bd8ed61dbc2de467b89a619ec27a41d3879e074a41fc6fd13fa3412414cdf1156222dc414483d956a22444a6481d9bce37ec40e41c1859a00ec0e04837855a2e920c8c02300422fca0b5c16b03221aca0cfc19f03461aca00dc01900362fca414ccd9170e13da2dec5bd136d05c60b8802a904f32dc5584815807610b41928841164e3092404ca830ce2219a400cab50d261532391c4bb13bd195e32b82a4842b08541544721995e1c7a2dcc7e71c6914b666f85b8867734a43918aae844b2adc42d8a150e42089419d41d7873e15b43fb81d719860ec429647fb8fee18fc67a47f7991a14b23face2d19b11fae64a84f48e672ae42c587328fc71c7c1d88d308fc30c942c580828fb7193c3ebcab3085a01d420347d5916e1cba3d5c89b1b3913de6f284f68e47323439147a7991a32ba293cd1b0a4d13de25a84f68f4b111433e479f941a27e44f6479d89822b0a3cbca1516751e1622a88f0881b2acc192858b0819101e55983250b16101a3c1c81710122992194c6bf06510266109809881f7022407f80fa8ed320ec241476790c60a8a39fc8770e1613b44f44737955a0a8c0bf88e6894f1094253447f955e34a42a4847e8e63163468c472f8c8233622c4c5490b111c8e698871f8a922fc21b2c62b06c91b1636284248e3703bc5634713864a0e42386c87714d1078e558885503c51bfe6508b9c8df301fc3b346e9942a2cda36ac89b01de1ada363c89b085e1b92252cde50949163e028858e85c70a941718be48c23001c308439d9bce0e722fec5fd15610bfe17f8ab485d713ec17542ff956221544c4888d1562288c53a827512ca0bfa259ca770965028e0518bbc816f284c53f406f816e081403746b985822c2415e46b391aa190455846af965219ec27846a986e63734662469d8cea336c645423f84da08fa290ccd70a411a1e4e38c8a89ef336427b867b984237ea333c2ef0162116a054c08b009e0ffc05485288ca72ad43488bb88c9f0134151463d992a32f44ad418b8792062a31cc17b058e0b0a1c5c3c906420e2a310c3410e69186e55582c91a49180609c858b10f1170614185c082173074085853c850b2adc391828518810dce1b98593162a2c346e145ff864e0e122fec965043d17e64a38c588bcb169c2d683ca8bbb32bc5f884950b7f15242a545b98b26270417443c3991627041e145998b3e2f5204dcaed01362af22c7c04f0e8115e66cc82c28adb110c51a456585a6249449082a88ac7370c645455992ca24422a6cab512ca1ada2a5cd27191514de55788130c3511f62408b2108f914d6604846d14a114b65578d290a92149e6988cf485d30ba42c98b15161a336a290c39f19be2c546e68cc519b5147e1d88c8d0cea331209ec76d0279068621084430f2609940d0450b8842110c3c98a350341140644d8da489fb28ac55a41b7873e06da27bce1717c113d670b8c0289e3385c38944d39c2a300a25bcbb10f3d12d65d88e00887710ec3cf44a5887638021cdcd49073512566a48c7c88d734d46a6435f86be347a233c35f1a41002e1af800a86070c0c68f444386063482210c30300150fde4f1867a8787278c35943b193c634721b9c3730c790e961b9860085d30ba431e43a194961f82059c77101650d6e4ab8ab686932d5c55c43479b1e2ae21a2ca7b15710cf64138ab2865b292c2ff432982d22caa191c87d17990c5e378880b0ff61fda06ac98b01a9031e4c180c685bf081c4bf42d9803e2f42159cdc915690ac62358aae853f20a4555428f83462d2a143cb6915690a164e88ab684eb0cf455b404d86a60132128c1690d8d092e0b18b38846319ac343422d8af22ae2110c0111ba907de4b48d0683a321dc1164197801e1cc20bcc8851afd04ee0c0813a81bf1dd445f40c981be212c0648ab901be05e455a82f5015a05bc16680e71bba081c16185d51afa2ada0bcc0df01922ae40738ddd19f22ad4556817881bf065c06f8d9901ce377455a85ab1566221c4a886e4832f037c16680c91b32310c1b986010606335c66f8d5f050a2ae40738ddd0fea2ad43488c5315a20d1c68e8b89186209444b685ab032e0acc6d08178832f2acc4a88ab912da221c4d28cd706ba0744674894111f6065c39788ab053e33220e8c5fd198a35f455b41799afa2ada06fcc4306e618041818cd719be357c1428aad198632443fe86750de20d1c68e8b8902f2094469481d101be2ad20eac62b116222b439741d198a626942fe413d8f2604f202cc6df00b2338c5e340c98192260455b41b39ba6) (ReplayFast.packedGroup 6 0x1abc149c61d16c908760568437020a145a0e0c3250b16154c20e80030381075e487890901de184a0e9cab300ae0bd405689f707d20fac51c82c908ad07065d0853482e32fbc1e988b081873a8c445405b8f661ed44834057956a016c02b8047156222444008b730d2a33e45cd405b956a015c06189690d2202ec44d83df0682252c02d80c3156a25a434880bb112e22645fb89be80b72ab4286803b059a21240998d9900b5030e06181711b5e366455a805702e22adc06180ff155e212c27e851701de08720b8cab1156a030c44889651b0a0932063c58b1669030e02b80c316d62ada061cab501862adc0eb82930a1a074c063889b0316070415340c781862ad455b80c703ae0a4c0b8803b0a1a013c05582fb05a603bc56a808b090e0a8c000831b1596285c56f42d3956a02ec59f8d9c85272ad402b8ab702f2326459f8b8f0ca1075e55888910f2e2dcc40086951b79031e02b8ab7156a2abc06384fd1095031e0618ab7018e013c14980ef03ae0bd456a429380ae2ad4557821d1095075e55b808d1375031e5578a83156a015c55889651122216c3cb88271af2075c286803b0772289c1ec83410bfe031a0ebc1790e45030e55a8057155a030c0278ab71afa0a4c17d832901de2b54046808b061a075c44d889909fa2e94109854f055e2ea46cc8517009a375c32782e10206041441d8501063609b413085ad0b4e2e842368d91079a306a0ebc0c3155a2ad455b8d7d0c82032419489651be61e8c14982fb009e03bc56a808b1cca39046ee805718d6314c66182e9134a3b5c31d8ea31ae6143c6218c8105a6075c5fd8b290f520c547598441015e2b1c60e87c1110a0dbc37985fb1d9e304c5cb88f319b2328c1a344419cca3a8c31d8d7d0c8203246f987a316521ea418a8d730a1e31ac76b86e506820d1c4798b9718261f3c442836f0de617ec7678dd718390d1e3208cd91c5623541a38605025e121a169c08d05a62cfc6ce42d39ae627e441f896712be046c54187710dfa21bc3fc8783086218241698909132a266c5b04329955a2ad455b84d708821a4c59f8329194d110655a8057155a2adc26b84fd1132225c5fb8d99018635f432080c9112237cc3d1889b1cca0a4c7208ddd18d6013c6298cc305d2269476b863b1d4616d44378c4319020d0402681d717f62ca43d483150a7e02340788529087210dc08081031d6630743e0888506de1bcc2fd8ecf18262e5c4798cd91c56162c10c834710762e8422085a70aed14fe44c830d174a153c19444fd9132225c2008b7089af399406182931c822ab455a8ab71afa19040648ddd00ae31ac0278c5319860ba437e89a51dae18ec7518d851ae602ec2cd850f1886320459f8b0306822d846f987a3043a075c5fd8b290f520c5426b808d0a52040460e8eb30f8222141b786f30bf63b3c6098b9711e63364715821911aa1eac15044d7967e112c46e8173175226a44d68906843b02ec349862904390d1e46a82a18b162a82149cab70186013c5568ab500ae2abc3b88401150618a46cc8873107e35cc4fc821d01de257c4b388f702360234395872d05421e0c218860905a626744cb8b60843b02ec2cd8695167e12ec43f885711ba14fa061caad0dfa2ad45588891156e2c0c1994069803e008427e4057909601a455a853100d21df455a8ab3115e10b455b85a100ae2ac4061870d06a213e40c5804f15660c94216846d15420ffc03d8d991195030e0618069156e087455a877d0dfa26042ef89af0c92025c52d8a5710de1fe440b843110662ccc2da86710526112a061c9810bbe3664557821905de1854061804d113620ec26b8aa080af2acc3be85a1064a10b44b28d6703b21c3427c8347090611b41ac8057154201ec202897b02911f6e0268ab307c21f6a457c069156a2a4455b4613811a2fa21a3c693012e0d1a1d5c4f90c250e561d583950595222e44589770bf61bcc457836e91a3270456248658de60dba034cab919f201a2203cab3085a101a034cab500d21a444b486b71132225c5fb89be80d32ad437e8ab31572162c55b842d064a234403d80ff080a23c40348ab1009e2192468cab3156a2adc6be842d0dfa2ae44688aaf043227dc1f488f11562030c44d84411076286c09d83c690cb366429d4441956a226c6be83e9155e0864192842d0dfa162c3fe8aa10a1e04ec1e3838d143635b41f088650272051c51c8440827704ec32740c3809e0bec55982191afa0c9421686fd0b16341428788d511de2a842028b27070a02f40618d9d01ea2cfc36a48ef864a10b42c588ee91a32acc55a8ab71afa0c9421686fd1572162c3fe87710c5227dc1f583e911e22ac4488850f1a0a226c4688a110102193c20284550276242a488cab3085a162c46a8aa10c0a04bc243490b878e0a9c1c68123007a2dea478c89112ca2c0c35b48ef91aa14d4473c037079e0e1246ac32508aa20ec2438afe91a3329c5808ba49197232c202416b9c8e05ac64341b785d227040db48cb80d214ea458c7c119b222c2462cb971d6622fe3e189bc91632214479836f11a21bca457c4bd115b1f3c75948ab9d4e222a454cdf115621e8c5c3843a911f337c58a482390463b321d7c3af1d7d1f0e56e87c291172b7475f47af9c9a397a3cace4b0f5d1e4e7258e5e8edb1db43ca442188421e4a005c00b0f251f7678187dc8ec3))))) (q (q (q (ReplayFast.packedGroup 6 0x377473285d51dae37944ae867b11e62e5c3e1888506de1bcc2fd8ecf065102de4a988071709019602b8597155a2adc22085d5156a062414e8ddd01ce354c6298cc305d20e7c021856d191e10ec6948aaf052619040c2818103a6399476b85cb0ba218ec720821d134a34147518065150a29d406f8e2b0a361ea418a80b714d629d453e8aad1d46314c66182e9073e15b46478d29155e399476b863b1c8220f446d87e3000e13dc29e8170816f37cc5fd8cd911e62e5c0618ea7148e391c71a87e312b9019602b8597155a11042ea8189156e3414751850f156a0a746ee80e71aa6314c66182e9073e010c2b68c8f08760a4c5578daf030a06040e985d10c76087402780ad134a019405b81d705a6127c0808103183a054407787d3090e193c41d88b50636319c28e8c1b08d9054675180571cca074c31d8e41052619046ee80e71aa6314c2cb8cc305d20e7c2b68c8f087637cc5fd8b290f520c545578daf1a52175476b85cb0ba22c5c55b821d009e0bd44d2844b0fc602346f2895d0cf63acc47987c1172e304c76785fb097a0dbc37985690abe155c04c8263078e14cc19081510f3a120a0b8c8f31189037e1f08219176902de02b8597155a11042ea8189156e34147518e6503a618ec72082930c822ad414e8ddd01ce354c6298cc305d20e7c021856d191e10ec6f98bfb16521ea418a89f913fa143c5578daf030a06042e585d1009e02b44d28917016e03bc21887d3158e001c20e40b7955a17547518c5319860ba41cf856d191e34a45578ab5053a37747328ed70dce1f8c2c1895d09ee38d44798e47172e291c75380c31302285c4f4406598a6330c174839f0ada323c6948aaf1cca2ad476b8e41155a259442d8d670b8a1b9c3f188f90b06379428d84b51d661ea418a81708087015c2cb8aad156e11042ea8ab503120a740c281810526074c3148a8300ca36bc170850f0086226c5d282ad01be19c4327883b127e0c6c26b89068087015c2cb8aad05c227e4287829300ca36bc2208ab703a62a0c31481850302013c17a80ad079a06f4149864100ae165c5568ab70882175455a8189053a377407380ad05ea074c027806505c227e41e68df30f46143c6d78a83030a06042e585d1198626946a9804312320f4c6f98ea315b237747328ed70c763904629839f05d2110c47e86e71886160c1d8851b0c3e1ea4647831517f633644798b970f8622141b786f30bf63b3c6098eb28087010c0a68107020602dc07787d3083902de48b8a83156a1b9c483805b0f6202da0dec1d705a6214442b8107020208c40de80ef0fa6121c327883b0636319c2698330837b02ec22586710f6e1ecc15281bd1789135e30b8331078e134e2aa846c883b121c327883b0636319c30b846d0b020f2a1e6ca83156a259442d85c510ce1b9c0a6805b122e1ec408380b7816e10ac230872885c30a4c02b80651b5e110455a8ab703a62b645418597155a18a42ea8189053a37740738641030a06047328ed70c763904629839f19860ba422189a51aa6341420e889b174a37cc15680df0ce21e8c3278c43127e0ec40ce89070c3e323c5fd8b290f523a8c41d831b07a60c5419883e11c5633644798b970f8622141b786f30bf63b3c6098eb2853b27fc4438d0e80cb2adc54180570b2e2ab43148441053a06140c08ab50b96174414981d305ea02b417089ff0a1e134c44d8ba5055a037c338864f107624fc18d89070c2e0cc41e685550ed211b466883c700ca3182269c0570b2e330c4d28c531aa6134c3ad8c430761134e02b8597155a0b8475184411cca074c31d8e41052619046a98c53073e330c17481a10886099464789ff1bba10ec28784d300ae354c629839f0b2e330c17481a108860994647843b1d46110455a8ab703a62b645418e650baa3b5c31d8e410526013c17a80ad134a259442d85c5068e1b9c621814d0b060ec407f851b0eb61ea46f28315096a05c475944d39be62fec59487a9062a2adc56c8a83030a06042ea8ed7015a37944ae867b11e62e5c0618ea7148e391c71a8e2b085a0f842c5832500ea103c48d808f05a60404631853480eb10b403a807b0543121c41d82a085c3015c6a98c53073e165c66182e90886099464781a108822ad455b81d315b22a0c5568629052619040c28181031239942ea8ed70c7639044d28d05083a226c4438ba51be6373c6ee82ad01be19c45fd864f188624fc59483b1120e1ea43ad8de512ba19ec4798b97074e3a8c061883b06360b84753444180ae0bd4056845e883b202450a89f287b329744c083711b690b8652383311c8e0f8441742d385ea145c5ad80ef15910a7e5568609100a1184356429380ae0bd405684411be2074c02b82e115620a1c6ee8d5318a60e7c2cb8cc305d2110c4d28ab518860ec430f8c8f17f6039c454889112ca1b9c1a0863b1c822c5c55682f5015a0a74149805715620b842ea8ab5112225942cb8aad06660f6455b4293955e34a43f182d31bca1ea46fd841d11e620a41498e2b0b06325414f85b102822fca20ecaaf015a2ac42ea8ab5112225943738189066618ec7208e651dae0bd45cb83a7156e15bc50a885b0bc603dc751841c88830b2422b441d83e6112c75989190b0605c21eccab110b627bc2f1434790b625946bc43299d66304a170c057015a0bd422f429389a60a4c33d42d39652) (q (ReplayFast.packedGroup 6 0x121a1d7c5d5075d0f06591890680e30b1c09b858d040e20ec6398071188a04d4321847c875f11346e8439b89f20d4419083c9071d00e61e78038853b153c32842498dea0a7211cc1650f1212ba11bc249046e08e2175c12115f9097e2268aad05d6097c08e84fb026e1634103817b058e362a11ccab710a208e438c434781d22522198c78907ad043e0878ac2865303a40d242a199ae0a82170c6c7070900e601c8712845726046d38d9d1b522e9210ac22b04290b5655b89350e1e153a169ccf50b7e0e6a150caad198619d42b1429f903a38d2149c63d1c690a0e50f86f515dd098651186d70945096e1f483eb146d087675483ae838b2c1c15241bd837a071439089b907ed086e3c584a903a72adc42a8ab7088a2adc51184b2838b1c7c0decd271a622abc5f88a810bb905c61d286a882d3119c51a415194ba1ddc53b8a52800f2adc0038140828f0f3c12d41419572260428c413b93422ee2065c74b06dd030e2c282d4817b18cc38a874c815725a4684407595060d1a033c9cd16aa2a2a032c0ad0919015e468837280873b5c2fd40078086015c0a8806500ce02f41778ab512d2001c556859500d72ab40ba81bc800f015c05e8ab5042623b455b8007112e260c50b8b60800f001c02b8e650086019403380bd156a2adc4b4821311da0bbc31d81511c8201ac0b2868b172232ac59686b70682160c44d80750b2a02ac0de40759bba039c3208df30f46146c3d48a83150a0e9402b82ef1aa6330c1b9856d191e2fec66c88f3172e0e9c061850f031602b4164814111d601d2061ca751dae3a8c68b8993028d01ae55b8007150a010c02b80bd156a019410988ed05de01ac021805700ce02f455a896900ca084c47681c1054a0abc55b800714d629f433482ef02a2030c0de85948187244c48a854f054a04ec46d84610da6204422e8bc50f221a6c394406b8a4617a44b481c10a9e0f043248a6b14fa285c352869f0d4e01ac30640759aaa0a9a035c7510e99001e0218ab512d201940e08ab7000e05a40b388971306215c2a381d31959001e02b804300ca399403380bd156a25a410988ed03820bbc0a8804d156e354c003866f054a0abc03581bd0b2901ae337854f0782062415282af1d6619cc04683d90cd23b5c320863b1c82330c03582a5120614e2035c54510a2030c28780cb1c560f84216807500d6023c15040cb9bba039c1d283730ada323c21d8df317f62ca43d48ea3062a33644798b9718261f3c442836f0de617ec7678ec70a5e267c4cd862f11d21a9c3a640c38e060a92003c04300ce02f455a896900ca070455b83d902a201344338523120e001c0b282ad0d16196c65586b70682160c44d80c3198605bc01d850d10ba0e1a061c0650c7639040338ddd01ce05443208df30f46146c3d48057009a02f410988ed156e20ec1d28e651aa60dcc2b68c8f17f633644798b97074e030c28780ad059228fc2c688eb02e228e2061ced71d46345c4ca8146800f019402b8067017a2ad4021896903820bbc0a882a5055e001c01d80c30b29001e0218057017a2ad44b480650196084c47681c1156e2dc42a7815110ce241c24f85231226245c2e585d1027628fc0e481cb038a2cbc377889b11b60b9400382830bca09820e9c8dd17fd06f601d80c28313224427141718636175a0a3ceb31d8e22fa03ac3e1085a01d4063413b854a1afc1e0854f0c92354405b8a13053d032e02b80bd05de02b46d840bd80ae165c05e40c38a1a06f205ecaaf00ca2adc0218aad156a18a44b483e30cb60704152406780ca010c55a8969182d019602b85971566054402b829305de084c10d858b043a013421683250186143c47380cb07d20fac1f08a39027620ec03281470aba019c29a83c7080a02f41c240cb95660c94216858b0fae1f84204883b0a69030e0618151009a0a4c55989f70ace21641f040bd817a032c22b40c395660c94216805702a201342c58293042623b41778aad00862ad44b48ab700ca0adc0b88cb107c21f6c0c48a750fae1f842048001069e114c32489f11766074c41c833114260dc40b285ad12f21aec543891f0c22030a10ec05705260bbc5568043156a25a455b888713fe075c33b80af08b5086e556804302a22ad44b48ab70ce62a0c31483e3134216d42178677043a0ab43ba89b506ee1adc44d8ab3064a284410d4293808630f455b421d974a1ada10dcab3085a162c1928407067a10141f4841f02760a9a0e9cab3064a013455a818113620f843ed889b174a114c0e941d7830e062468241d3866207da0e0c68f106106f605780b108ca16d4243831b1b0d06162498df282e3084c1778ab3056e01940c283e10fae1cca0a8c043156e2ac455a88911562285434686a10a99040e52082ec81bf2ad4345854c818710540e040658302086c15b404380ae0bd405680430592115a021c0570b2e2ab455b84410baa2ad40c4829d03a60a4c17a80ad00860194448889711320f64061851716b603bc04680df0895030e0e9863b1c820a4c3208ddd01ce015c6a98c530b2e330c174839f0ada323c21d8df317f62ca43d48e651d460c545578daf1a5226940808c1d0fc6030a06fc1d30c76390414986411bba039c02b8d5318a6165c66182e9073e15b4647843b1be62fec59487a91cca3a8c18a8aaf1b5e34a455b89a512320f4c3f180c39d46) (ReplayFast.packedGroup 6 0x2acc55a863b016e38ac73284b519b223cc5cb8381148e391c64385a7191237746f9828312ca037445e45a997922cc417c85a9130d156e36b8a170dea19d466b8521158a314c18285ff0ab6330c38b89f08327391c7158ab31cca138c3d78315172e16846098a470f9e394c72a8b430a0a24c40c9836e8b5b001c55a825b0dea2ac44488ab30f3e15422b2c0ad059a00ec36e86df020e08c45f745519562259423c8a1f016e1bd455b8bc30dae2a0c466885b16e212fc3388cb487270c542d6425b957211341c98da304b514ce01b83cf1949128e27c876b10820d5451943939572128c1c98aac8947128c6818aae89472adc5598ab5016e001c23c86f51572175454186d7142e12fc056845f05f235ec5d383110e921344335875512be2c44474811b0aa2159212eca83103e25a405585f881332ac40038b53155e084c4b28ab310b60c4421285b1121a17141fe808d14d629f4178809904ba128c5ca874900a21d543a8853308560014494827e8c572ac455b8bc30b7a20245b84615851e01d413f82f908bd14e6211805c8a272adc5588a231572084c2ea84f9089a0c942898a8510b614e22d4c7570e910e4e05685d5040e196218ec8c7156d05ae71584f702d6138c1c9416b9c5613dc4ad8e2b156623cc3c9816b0b5104ce556862b0ea62364099419b8c3e37ca099c615155902e655a8a17059a221c2c580ad05e208645228457179217442e5870b0e7e0c7405c8b250266066c415849d07fd187e55a896510fa2544373425b957217541648683040e096a1b8c37114a5187601e870888bb314c2908cd7139211744dc8c7a8c2b18ac5cf452592a214922c3c6f5142e15b206ecaaf0d96287c55a888712a21bd4607865d0bda12fc4c189cb138a264c31a858716e2319436c81f301b9184e3858cb28c232abc54186d70cd6114c5d388ba8a8f3a8c35988890a8d17fe32d81a50a9d0d961b28aac897f203425f45fd81ba109212dc25b057109d636b88090bca09d22fdc52119ae2ab4661867519b631ea2fbc8090bc917a631d8c6e8bcb0764222453d886e14f22bcc40719a11516163817b0af114e6226858b1b3e17f2094c66102fe04a215fc2c702f60afa15dca370575147e4558eb30a3d067e0c8819f00361a1a28fc51f0f9e15141b7874b0a723a8c41144bd897a23d22f1cb470caa0a92005c35f0015152e233800a80af015c233452d8a5a119a24ac7a7051b1c7c2a584948037064400d828c8abf0f1c5914329942e0ca2149c2931c8d0ed672083b4883f23cc20f863b0abd0ed6259841f1c8e0ed22d0cb970b4117764b38882898733cc41b883a88b71fac6ee88d70986116a2d0c3a70b4116fe41d848707c221822decab112ca2332263cdf115623224263454d8f8622ac2a645b991361ce21bac3d3021a24641ba8b5a8ac7336427a8315190e158c20f8e4707a62e5c5a185b88b5b1f045cb85ac846f315411b82a881970c545cb80ca8b5b304c2a6c5050a461bcc1b742258b5a3aca10fc225043d068e3f584f50ac60c5471687c10c76068a22dc41f172e13d4723831508b615322dcca470b4116b655187cf0a020dbc3a58b410085169e1ce85b88b433a8c2bb459b972e15da0f1c1e30551032e60987c30195129e4b28aaf056a129c21285b10131165e45c86350db515de45588ad0a0a15dc1b7419387a6064a14fcdf1053d0e0675183808b0b1f7c4e586e28197140429180ca8b0727c44f688990a9d160635e8772870322ac4568505070215de37980431d6625122a6c7c3115615322b6c5ed16920c42263c7eb170e131a2b1c7eb190e155420f83928abf38b464345579d9614e22aace4109e1154e3d382d287870f0c65e454799b2151a1c9c315172e154a0d1c8f30a0a2e5c0d1836e837b344c0de83928aa7304c3e1854d8a52148c43245478f8223cc2828b970702068e60981938a461bca055c193034602aa11ccab902c208e20e9c16302ce074a02bc3a500ae05c2296c521073e14b22a2ced10ec114fe768876e80873b4402145399da217da29bcecf0ec114a6767876e8a473b3c021451f9d523ae228dcea7104912d66f384b48a333b5c32645059dae2212280ced70fb913f676b864489eb2ca43ca44f189e21e52271c51b0f29135e59487a889a72ca43d643b18762187a265cc8d0c3d131e3f384f489871f9c71b44b3992a38da0dec4b30379110e3b8844287ef0fdc55c4069803201a2230ca2908c104ee09d8ab482e72cfc0b942e3968e0b8a1cdc39b15cd130653a8d00845708ac55c44bd8e0e1dfa0e0c1c115690f0e1e18c48816f27f405b44b3836e147a257c307115112a6019850d0f0a0a8a23cca1d001107c6192858b0a1a1e1401983e083d733a467581eb03e111be1e3871288c32f2c37d41b7836e05c222ec3b11a61116e5238d5908810a16142848088a72abc33587cb0e01110e54186d710261f1214ec17901d20a72220c80f19a9107e65d87ae883b2d1c29b416f943205ba20dc321099a11e220ac4c1098e2b0a204c8e50e4d09463c48250880f141423d8481023a130c15343f7896211ba016c48700590f5e53c89b4814f01f4145841b014d0cc61988aae8727344c66183731a362ab41fb839317e2286468985dd17e205be49585bc821f05bc16381370a1a2c74038410d9d8a3b1c2628c1d0996043408743cd84f2))) (q (q (ReplayFast.packedGroup 6 0xfc55680e9156a2244286803b02ea02b439a842f04421eec3b340e99aa600fc66283050052001c66b825b1566370c447850b08ce28d464784b70c763a8c5578d291c56399462989a501d2001c056803f155a0b3455c8029155e0bc422b870b0426279c2e585d1134a314c6a98cc5060a335c12d8ab31b86223c2858467146a323c25b850d00762ad431d8ea31a5238ac7328891143e259430f8cf30dce310c6ee842f09ee1b7c36e886d020a0c5472088f3172e15dc5238e470b4e0d8c67489b703d60654190814a81d32ac46f986410faa21b418a8e41033605ac6d786411d46007460e80e882d7310c1b1403f9cca3904559863b007e2ac43208e2b1aa600a40038cd704b60d9402b8171146a323c6f98ab512d22abc0b586750676370c66182cd0726305c6ee8bfb19b223cc5cb8ab90b96174475183a50a16373c62b8315015a0bc422b8199049a088c3e1850506de1bcc2918c131d650e4e5228ab8807f001c12d816b1aa600a401f836582d6001c33a80291aa6335c62985210676310c4e441b387fe06ca111c10d0a6630720b5ce41156600a4715825b000e18ec7518d531cca2ad466b816b0dea2ad431d8ea31aa6399466b8891143e259430f80ad02e21b9c4f48ddd08ce28d421780e7191e12dc27b8c5711e60c545cb8577148e391c2d382230382037c2a78ab68447310c33a863b1d4634a45578d5319ae314c4d2836319860b3401d8d550dbe307406e8eb282d72ac46f98641044625a460b83a502e2015c6ee850b146a256c3d18c8f190e1f540b542238c76399466b8c53073e1484296850b146a1e8c6478c570faa0c544798b970aee291c7238c8712b63774111416b9c8e291c0b5428593fe0d941c042478a1e062a01fc675156a335c448896f02e202ec19d8dc319861a8c01f416b9c8e3a8c27187af062a166a07bcd29155e17ec38f40e99d66016e73287a30faa016a014c02915662ad40038ab712d2196c40f8a17187e0f8c33480e906520a942ff85811705016e27188f3072500a602d8cc50c7e096c6a98ab91cca2ad40038cd718a62694290852d19b611e407b8641050a05ac5f8802919d233ac00e88fb12821d7c3b28ab3084a390431d8ea31c562adc7598a8309a2085c2e2895f1be629941c08ddd01ce1e8c62b83150f8214141b786f30a46304c5cb88f319b20ec45fd40298b96174458b80ad155a143401d82cd18f6349c2c68221026e0bc46d78bc9034e022c0ff807316b600a42b38247020a101c052419b956618ec7518e2b1cca12d466c88f3172e15dc523819b1c8d05ae14280f70c8239045598ab504b6001c23c8cd718a614b429089a51d46016c6628d531cca2adc7598a8308d633a4675801d11f625043af8765042e13444b2895f1be629941c08ddd01ce1e8c1d8816a88d7152c6628c5319b614b405689a5155a143401d82cd1aa62ae42658c8f060212dc2358c43149a349c178858d044204dc5e481a7011607fc03980290ace164c190847a88d73acc55b8ea31c562acc25a8cd90336064a1d8cc8f18860ec21c0c5251565066e2d38c871bba066c64442859566001c55c805b155a0b3452280ad0a1a00ec55b8bc3142e1b5c54186110c26163409b845f034e0be46bd8ba7129226cc5df890510ee0a1207bcab3156a001c66b8c530a5a02b44d2805b155a3a8c01d82cd198a096c6a98ab11be222444b2828f0c3e1b9c6218ddd085e0ec407386dd0aca323c08387a304621d745d18ab7142e3acc559863b015a38ac55a8ab11be220a418e86e91122187c42d807505e218c46ee80f70a5e256c5f78c8704c90c7655b8a8317862ac42de86e9126a216c2a78c650c6219c42fe855884cb39944368c6f0725068655b8bc3034100fe37a803e8447088c55a405b80b62ada111c88706390616080853281bb399425b818480b70e0412d8ab9156a001c1248ddd01ce354c33a8ab30ab6335c23389a5188609946298a4f0996323c21d8629142e172c2e880dd1d4618ec05685ad0c821bd47158e651d662f0c7208c57062a11ac50b86f512ca216c03a828f101217bc02d822288d737cc5fd8cd911e6064c5cb8c871826256c3e78ba30a0a330c1b7803b0066143451f82210b1a04dc37984c316621204291861b098a33421c0c67901b9099650b86f5103e02ac2c38bbb19421a6c67041a1942e1bd432d81a516e1037655b8d53000e037466183051b9a068466b84671a4e19d412d8ab31b8631ec23587fb0c7e2fc425b8ea30c7626947158e65156a30f41248c531bba310c27b8a4d10da169c18a8c6f172e15dc5238e411c8d061662b83150f8214141b786f30a46304c5cb88f309ee06143ea403f807e36b20c2c1851bb9037628685ad006600ec55c80dd0b961744056825b000e1bd455a8ab7142e1b5c31484c30b1a04dc110824d090216a430d81010af106ce29982a681bb39046938ea3156618ec4d285ad0c82096c00386f50cea18fc7158d531cca2ad466b8ab7142e09742ad8c5308ce06cc1328c8f01ba001c55a8ab3156e285c37a825d1a4e02b44d2863f1aa618441c08bf1188611721c0cd53000e335c55a825b15662adc2ad846704ca323c0d986f51d663904751863b015a38ac55c8e65096e315c18a845f0c2a0be46bd8df30e8e0e0206eccc30bf6310c5f88a4d096e313406e4381916e151a06eca831c82) (ReplayFast.packedGroup 6 0x2eac21784a7073503e66f98bfb01be33642d188f31a8a2e5c60987cf0742256c6438e47148e251429f836f0de603e42ab4105956a1a4451689690fa21de40e08b3281f3307438d837481ef2ad454a80f3967e326206fc4f9156618ec66186751c56399455a8cd7050a37745fd8cd911e62e5c60987cf18860e844ad8c871c8e291c4a2853f06de1bcc2ab8bd7183a197c48c803708c1026600e8ab91562037c2268ab5156e00745588891142e1c1c55c85d5018625945bf809881bf2ad455b870716062dca061c007003a1bc4409803915662ad450b8b1306c2077c028825d084a2a0c22184d110a20bc40778bce816710cc28485cb0185023e409877110de1a4c34a86291b7900e600e8039155a2abc55a8771102621bc3498695011d0246559863b155a38ac3ea88f3172e1f0c609852906de1bcc2ab8945148e391c643895b1bba27fc0ea8133022a0e02047cab717862dc201cc0391566020e003801d0e0e2ad455788130ee22adc36b8a170e92100423c835b0a22160c59f89d90f8e1f3413d842b0dc900e65598007003a1c1c55a87c902f60b345578813156e0c744dd86d7150630f450b88f5088602342c7874909a2001401c80ef01360ffc0794039942e1c1c409877110de18a405987170d26050a00ecab701f2096c50b8039003a2abc0418aad15722ad40a580f712d2024406f807b0b9617441928aaf085a023c0b6827d04ee0edc1e581051741037e5b08983130a268435b4091956a096c003801d085a00e45578083155a0c9437a80f90052043407b8c1d1aa6037c6f986411d4639047598e6519ae330c1828aad0cea2b142338a35191e37745fd850b0876068c4ad8dc30675023e557808905e2084c04780910fc2157413140fb8b162a840ad883a81bf2ad401486f511222ff406f8d610e720f442a7861d070903de55c814b0b96174412d801d085a0c940038039155e020c55686f501f22ad4014810d1aa6335c66183050cea2b142338a35191e142c6ee843b0c823a8c6948e6518a636bc4d282f1043203dc7208c1d094a05ac056842d064a1bd4014810d0b16224407d8c630e72115c241846d154214d416282a7072a10520b5cdf312b6116c6218362829700e433c8aae821b28442dc88e681f700a437a858b064a22446a08c630e72024c2438aa081f3354c01c800719ae096c00e8aaf0106330c1828aad0cea2b142338a35191e142c55a8ab11be222a461b86e918a6014431880ad05e203dc07d88b71c82216c55a896511221bd455c858b064a3a8c73280291ac2318c39c8ddd08da256c5f98ccd03463aca074c387070a009c23683e681072adc55c810d010502e6286832507ca121c38983c9078e06c439f846c81072ae455b8ab1143e2ad4448850d00760b342c58325042610b441380ad05e2093c160873f017211b407c403f92ca22f201cc0391572007401f80e904b62ab455b810d187900be03d802f0105043605c881481d3001c55a803901d1041e4ff849081d31bd440f8ab71786285c36b8a830b0e32840d28c6511921f1201fc0070072207c00e825b156a2ac44be8a1f12de2be431b803f155a0b3401d8673015a214c4d086ab105500fe0038ab10c6e287c57c896f112225f440f86f503ca1d1442989a10cae06d438a8dac807300fc00e8ab90b160c9421680ad020e2ab40ba82cd0076143412780e9006607c43eb840d090e20ec01c853481d32ad455b80e8820f2adc6a9800719ae314c290854b0cea14b455a8ab904b6007401f8107021a330c66d84cb191e0c040a58dcf1be638b47598d530cea148466b852d1986336c2658c8f0c8239044d283251d4610b47328ab502d6226c4438a111bba2fec6218ba312b6068c184856282d71bd450b86d7097e354c66b85210cea14b46618cdb0996323c3208e41156a11e44d28e65049234146ee89f913fa2fec4938cd918ae23cc2d08a471c8e321c4ad8c431745043640a88870219052e55b8007020e2ad4404885b15061b5c1418965143e1bd45e18d770b2e17b424d410d815a162c192842d059a00ec2868785102a07c4127820d0fae11b4243846e820f2ad431540e9956216f4404854f126900fe55a8007007e2ab407481a0820b10dc16540e9956e001c6a9825b003a00fc5568cc318a62694074864119ae0c1433a8ac50a96119c6e184cb191e0c0431d8ab508f202dc37a8ab91d4610b47328a170dae2a0c01484bf188637745d1843b094a390426b8315020a37cc4ad87eb11e62e5c2bb8a471c8e12cc3f88a4d1a4e36bc33c84470ba2172c08681a31d650416448879f0c121712074c6f5156a2ac4448879f0aa100fe01d82cd003a10b412d80ad049e00fc40a8ab7182e03bc1438ab5110e2ae42c58b7d006614341928785142e1b5c0bc861307ca2fac67984a9090e16fc2368c6707322bda01fc42d0076093c1928ab51562224430f882b184a041c11883b9104e2ada014c887118d007655c8029155e096c6a98ab5000e335c01f8aad198a0b3428683051b86223c074833b003a08846d087bb026e1c2c59880730b260c8420d8c71156e21dc50b85070da6130a074cea31cca2acc31d8e2b1aa600fc66283050052001c66b825b1b86223c2858467146a323c25b81051be61f544368315156219040748ab512d2305c6ee895b190e31bc5cb8577148e390472341059572)) (q (ReplayFast.packedGroup 6 0x26c01c40999b6e205203dc007156e007403d8c6b156501ee00e8069000e2adc03d8db701322ad400e8007156e260403d8d9d113631d45d68db7085a2abc034853108e236bc6de82ad01f6050204cc815155901ee21680691b3201ec5578ab5156e001c5488069085a0c9400e85311b5e26043be84f907361c3433f846c80f72ab4166803b09fe05ec04d803880d32ad455b801d000e2ac44488069012e0ce2034c01d000e2adc3be85de805f13fc55a896506b219dc02e401d800e2ad455b801d005e226c4438899112e21041ec8ab2805f01a40ba8099000e2adc0178ad9155e084c52e801d059a285c4c08db512da1e044f48b2f0e16000423282f1058101a604c8007156e00bc56c8aaf003a285c4c0896d16c100be55a800701322adc00e8ab30a1a0c942c5878500f610b401d82cd142e01a401780ad017101a655a8325085a143401d82cd1562209c17e8965015a229c03483e501d2033a03dca1713022a445b0842d1146128a00ecab7142e001c55a8981155a1bd46cb84711522026453a807b155e1ddc0a886d7159e2acc2d1842d064a007444d8207174a056c156867110762e9c3078d2f0ad60f8404982b6803b001c5568ab713022ad403d8aaf02a22acc192842d015a1ddc56785a314ea114c00e8a170dea365c548809916c20d4422683ab0ed608dc6978d7b087e0f8203dcab7000e29d455a801d142e260455686f51b2e11c454880990192226c44c8897174a0f641b882ad1566168c216832501f6056c508801f1b5e01ec3b489690cde376a064c007156e2ab450b89811a062d8200ecab5156e2ab40038ab1112200744b2833903e612e204cc141156d023e3f58555083e032a041c98d131e279409d40599562213c12c40398d9e0d4402c86dc803b2ac423882ff03b20a92003c039000e2ab46cc85aa800f007455a80070d2226fc3bc877b174a25a435b400780722ae404c808304320bc421683250b1603d406f801d156e2ad46be8ddd0192001c047867518a6148466b8169013200e440a8cc319b61fdc21d80831b5e1c1c2168325021a30746948e4115723a8c10c86411d66269473280f9064a2ae410c889b090e1ce413c40f981f6143c6d68df317f6068c4ad8c43074103d65568175007600cc28684870b7e0e4441d846d072d037e04c80831b5e00e455c8219003a1c1c05b896d08c62ab43fe860106a210b4192858b09f2116455083c713fe35b41c84083803a2ad455b80ad007210b455c8aaf01be023c55682cd007600cc6028beb07ca020c0f883250b1620ec286884281bf001c5578813156e1c1c47a86d715721f245418443180e214438e40b780961e6204ccab70072007455a8ab1144602644488985167624d42898aae8133001c55b8ab1144600e400e8ab9156a22442de896510b61ba440080511b7a153c15287990baa026410f8af30432118c20140999562259455b8a23155e1f2425589bb0dae35dc6088ce50cd6301c0f14091955a330c34e4039813200740038ab3156e02446cc8aad00760b3450b8707156a00e43488819020a0f7c4b487d1106a2d9c21780bb0382160c6de854f0dbe355444d850f0da62dd43128749027203d201ccea301222ab42868175000e335c66283051566370c4478467003a037c4098a351a522adc01c80b7156236bc07c8c991bba37cc06486410f4638ac7208c53134a36647598115031626dc3fb8bfb19b2064c643895b18860e8206fc007003a2acc55b8091157200e405b82f1156236bc07c80df156a32642ee8ab1142e1c1c3b884010dae2a0c62f836103be160c2c787490ffe09ec5028a0706960d0c44c887b04d22b5408d8cce81bf36646f98aad016605d4751850d156632646ee863b022a062c4db80de822b2ad401d86c710c6121a07ccaad00760b340038a170e0e2ad434a86930fde1fcc59f829d0b0636f43758d9d0da62dd444d87490272062c2d980f583ce0a9a078c03b0a1a062c19082e0816f1c1c061409981222ab455c896d0071024655b8a17003a1c1c55a8ab9156602dc04c8d99012221dc636844d19e631d45d686491136225c6538ba509862fdc18681ed0062012c44a83170bba03c440d80ef08c2298c306409195722adc0038ab5012202cc00e8d7d1bba3a8c04780991b322acc3fe86750e0e00e431d81051b5e030c6f980df99ae314c2968521146a26946948641156e3acc71580c91cca310c4e487f70876390462b831517f633640c988f3190e2e5c4ad8c1307421f3c661850506de1bcc2918c1d158e06140f484390a79030e55a8b0316e5024601c8099000e007455987fd1572084c55a85d5156e04146d78c530cea25b466183051b9a335c2338dc30996177431d82f1134a03dc6ee83510c82366405b8eb30e0e38ac0648e651d4602cc0618c1f1c8234a43fb843b18ae0c5407c880b0fde2dcc6f98091056a1b0c3a7830f0d9a16141cd89dd13f210c44f0409181be168c53183fd1a8a0244059896d05e203bc4af84311622236c16786ad14be04e45ad80f51a8e022c12b804b146e15cc151409186ea310c1d0809081f3007455980070e0e00e455c8c43156e1d1c7518e650132390431d8e2b01ee37740648cd712da330c6e18675060a373423384cb01861fdc21d8c57062a34a405982f1134a0d443208d991d66314c6d780f90e0e2ad4513885b17be) (ReplayFast.packedGroup 6 0x7cc2244009955e29e457a8af1001229540e287d9155e27644eb89fd122624546278758838b0714153816f0ad207820e0c2c9040e16340e041e1891608ba0e2c037079e21c430b83411b8101b655582c900d9052e00e8103029635c20e0c16f195202720a5c981156d04ee00e8103156215bc55b410395560b2405240d581aa2abc1eb813b0e6a23744b48a3b1482040c53c88df14a61e2443f8ab68277035455783d70662225c5d28cab11c219b206ac01d155607f40e0801d15560b2405280d51136052c55581fd012e0abc5d7889b003a2d844c6813a8297121c1568103141e27a206ac99901aa0abc0bc83410c42225c65540d5803a266455581fd0b1a0b240528dd905320f1c06a8465038a00c450d814b0a1e34ac55b414b93322aac3108897085a0d040fe80971bb2163414c83c70316185c0fe8aab1bb2163414c82a700060c9c1648cab02960ffc06b41c5955626640fe82c9014a37642c68299078e035423282a300e6181c0e2801d15560b24052850f1a562ada0e2c18b07fd0706558896f1122287c15981c1012e0bb45b0417d9302366a0bcc1fd15560b240528dd90b1a0a641e3820710e22adc01b8981142e34646cb818a8297263c55580810b6e179c52186c482331f0c10e851b0a463b2c27e851906dd035600e8aab06362adc2f88616814b2aac38586f51b4102666ec858d05320f1c01b8871085202cc164820716f208f41358271014a2e8428e81e10131025e0a58aac80d30464205401d803a33e4555401d955602b45558097040e0074226858d02de13e42ea825f059206840348aaf091603545588ab70dae285c3a48757030a05e455b8aaf03be1b5c53c8005064208542418a49099a1c420bcc24d054d035604b85d5155601a455780ad0916007412f8207156e03540e986d708ea071204bc069155e1e1c38388130da10226027808d01120f1c47f83c080ef0c6c30b406995562ad40fe8069040e0bc42ea80770a8a2adc1a8835d05922ab42c68299012e03bc6eb8959152205e204bc1fd0b1a0a6455b80691a06025c6d786770f720e6a0bcc4db031501de5588aab156a259455b8d03012e224435b4069955611341648ab70baa02b45fa8077156605e453a8ab50cd2081c2ea81eb0e0e18e45568069142e15b20bccab50baa05e41648207057207b40be8ca103de285c2b64077956a2adc4b480770022083a03bc5d50592081c0fe8cd3015a01dc2ea8013031a078a03bc077001a063c0f140778b22081c15183e100ee094c2bf41e3841a078a107c42d00fe164400b804100d60d544348319093e103c48d8978841b17546cc81eb16d907f60038aaa83e7226c24f88b30d8107c62128d1083df25a44aa41ed800e097a0f5c2f905e20bd455787870e0e1b420f4c32107ba185a0f3cab9088a06ba0f2c4b11571078e16482ba83af07f426441d582022a9a0decaad0cea335c66181bd1aa61a446298c43134a0cb20decaad0cea330c1828dcd19ae370c24a41b782022aa20d8c409121d06b619181d904220fda0d5c019003e00844ac40e189f604dc6f08542819b109411482a8810f314c4d281b680d72acc1f0892c804f009c555405d8c8e08ec2d182090d01009e33a8aad026e001c0d582c700d60d04013806b0356254455a40278076368401381b100ba021c066405d8cea2ab428680e119d226dc02e83211136309459381ad1562287c39f40278a1a00ec09b80e119d201e403989b700ba0c8401381ad184906c6323823b0b460b7a035c1b100d6363455b406b83622ae40d58675155a04dc00382c719d633a43af87650b46295452c806b03622ae40d58ceb19d21d7c3b281bc80d700ec2868ab505fa10c455886e700d6226c1c589b712d62d520deca5914aa2ad42188c16836b33cc4a141b1800e19d4556814b81f62ab4110814a83572aac55b8ab300fe001c33a8aad058e308c10482070bbd046608c86f8834f2aac16489ff110e35f44a88d0503ae02d417a81a708ae269c55c41a78dfa05f403241a592a221f43734065859201920d0c17d0de20ae20cccd130331067e55a89650dcd006e27b8cd9003632f20cdc3c714350666643819f0135065600389db166105e617c881908bd04ce3d3813282eb122c469416f813e04d423e416d957229e44b9416b95721e3c3424143955e15246948d13073e0c0c08b81428147001c164807f1ab629e409a859f17ce08ec051820903f60a2438086850ce2167c43b82ed1ad2360a0b4c0071555056e6ee864101ce1e8a0a8c923154a0a8a0a5c2c9155a2cc46d0414385d2149a0a0c203185104ce6898cf502de0b4a08dcd13073e0c0c2908c3319ae2ab4661867519b6154a08ac04719ad03fe55684ff0076069a069c07901fe034a04acaad05b600ec27f809514ce14e40d54109934a300462980070379041617c88130d7103ee2c68dea813f027c6f140f980fe0b742ce8240819f304c06740f5955a0b6c01d888081d3322432087ea8123335c04840cf8a5225142ab80ce8127181404983e081bf063c01540cf8de60dba065c34105f903261a0833e8173258440085e4813732243208c8680c707bc03140998a06172203dc819194215b408440698de2206437f4039948e322c1494007956a001c00e8ab70e0e260450b80691b3201ec1078ad9155a2acc3758099085a2ab401d82cd02f6)))) (q (q (q (ReplayFast.packedGroup 6 0x2bc513842f12ca06940ea8aab03d22ada108cab112ca2244373842f0d6e02bc555836704222ac444889650dce087c47185b10b220804558822d03fa2aac10c820107d22aac03f82c9003908b611680c3156d087e558889112ca2aac03f85910dce10bc192840484232acc0d281d5156e285442d8b3f03d22a1410f41e9956225940fe82011122030c46787390b1a084436484ef03d20a9a00dcd13060a0c0c08b863b1c82399455785491a52370c01c8ac50266322c12b88c117f6006c47942b79cca2abc2a48d290c76390468983050606045c6478bfb19b223cc12b80d7190e256c5f8837311810ace1a083de84cb2ab40bd8da0843f087c55840f1879203c2035c0b1002a1cea00bc011002e01aa0b1c16302be0ca2124c2070491094e1648007129d094613282530a6d068e13282510a0104ee69d8ab4811f2b9409d4009811e00240d1406780ce2aaa0d3c1a7156905460038150849f12ec2f14225849e0892087c007021d06960d28ab482df05bc55541d583aa2aaa06fc0df1555034e0698aaa853f0024452429d80121f92051caab01462ae20a0c00702810a5e0a78da88527001c5bb4289800e2de2143c007138503a607484c68137026c14f4285800e376213ec007178109ee1aa8bd28363216c21e81d904b60fdc0f3888d036109de0038d13074a0c0a099cd13026509d609e8dce84d31f04128852304cb09941b74007800e2aaa133c007155509963a580090de501260248ab884c7012455c40b981722ae20bec17d157106b60d68ab8819f0024067425f94f22ae2041c083157109760048264832700240c9405b8012016a06ec00901b9096e2f28ab884b309d455c425780121682129c0090a5109460048504849f00242bb424b801215320e9c1d31571086e10d8ab88493269c55c424184962ae2116c009045908ee5488ab8846f15bc55c41d183a22ae2118c0091a8907660ec8ab8845f359c55c422996162ae2111cc2f1571087639e8ab8842b00245a8421397b22ae2108c0090931083e5498ab8841b2c1c55c41f1895a2ae20f7c0090af507b64c68ab883d72e0455c41e393122ae20f0c7891571073e3c58ab8839b1e3c55c41c5801215d20bcc0090911053e4c58ab8829b263c55c414b8f1a2ae20a4cc8701ad051655c878f19ed03360bf898680930024024822b1569012602480b9028a2ac205ccab500921a44004896f0e860cfc5668893096233dc46f814880930024555800702f237640fd8ab50592052c5588049068225441cd82430b463632024c00902f2052c5588a75155602dc27c80071bb22ad46cc80490d3220846c08cf70d0a1c3452a89891316285c25d85610dca0f542da8317055a199444e889f158e2c44218814f0e4a0c6c68a404982f2052c5588a7509f21bc41788aab000e37640fd80b91b320b240c580490b461b2468c839b07fe0f1c0018dd7008a0614216861701de0f540a68757064e1fbc4288b2306260332024c17902962ac453a80490de207ec6cc8009155606bc67b89890fe61fb450b84b10dca0f5418881cd03ba2b1c3a087530b5e099c4d181f082972ad40e289510296073a0e2c1c50f1e1fcc3c68b4c838b2aac00384f902f237640fd80b91b320b246c086c9038a03246aa82a706421c342eb41cf867e07160048ab50d2a1a4c1a2404982f20bc40048aab000e37640fd8ab501723664164804717ea0b4455885d31616071415880490fe61a5434983448093012427c833f019225446aa85c1054e191c1908073071e198417541c5801217dc33e4179955e0024616414b8422052a05cc17901721e3c3f9878d169902e6004889b01722ad20bcc3511561053e49184f9000e0a8c330812f08fa05bc6f082a682971fcc313414590321bc40238ca1028a011c3788a170ad905160f78ab48013002455a413b8546053c2e14039860a2b144608e651c8218ec6e1803882330bbc2ca40d79c8218ec63f409d813a327206ac09d1ad5024603f85910592356c0568d6a80832b9414b400983fa00245598aab13ee01042b883eb155601fc164801d87b630a41514009803a040c004817d156d01b605682c907fe145c311806680132aac0fe8097029627fc287813b01aa02b416482070b1a226c4ec818b0012013402781c107fe145c29d8b5901de0a9c1e38003006e185c4388aeb064e0c6c1a087b900da023455582ad01520fd45d28aaf090a0944066406d8c9e28e41578ca700c90026555813b0296143c0fe809713fe226c0c589d913ae081c08180ad05921634004810107fe34640b78aaf0ad229e457881e0801300740fe858d040e2aac06a80ad012e052c4ec806d0276143c4ff889b0316275c75181031cca0b240048c53073e373466b8aab13fe22446f9815b0a1e226c0c58ddd0c8218ec72080ad0592009c4d28d13027204d409b83c7054e330c08d8617000600dc66d8bfb064e0c9423b88710f4e135c7158ec506820c5466c88f3172e02444ec89d714f22bd4578887914aa2e9433880d71a86020449f85e7039e03344898c4f162502465578d290a92024465e895b190e391c52381190766200c46b8c430c0500265e089c3047a02040048aab03fa0b242c689c3040e03540568097029601b409d850f13fe226c0c580b305320bc468c81791bae09ac13883c716b6061421480ef08722b0c0468145156e) (ReplayFast.packedGroup 6 0x5c31d8ab51c82399427b88f3172e1f0c12581a301ae148c6438c1312b63ad44338df2826702cc2c68281050e198c144411d9c560522089caab002e18ec720892f1c56315c18a826918262e5c39788f281e3069c00b408d811a1b1c6cc81d4811b087c64c83cf006e21c421782b30dca2c141ea8899156e366456381b7155e023454186d70839036603f842d01b1026e0128ac707aa10bc0ea4025804a026a076c42f0c3103a65588ab51ac2224459f833281ab1bf455a81a50421028e26b84f50c761fd2045caaf1a521622025c8c1023d005e045804b15622ab400b8ab5045e2ada00bcab3155609f409789f7002e0f842328a2481172aac559826700fe167c074842d064a282405180170f42035410382c901162d3c0a88487033503560518aab04a62aca051c26715562acc06a80a3155e07ec6dd40d581da0354104868504be07ec55740d584ce2aac0748ab3064a10b407880ed1412167c03f82c9015a040c5a780d5078e2984088850f17b617ac36040f181da012c556889b16c2285c55b40ed97162ada074c04b155a2ad40148ab681170b240a0406981de25a4563405b83da053425d801e80972acc55580ad0b5500960748004803703a4002cab10116221c00280f11559001655b811d00962ac404588870316285c28789f3004a2acc0788cc30642008460e8ea30dfa006c7208ddd01ce0f2444b88990c7638ac6f98191000a007c0fe85491d6603b4179891911d2016c15982c90cde0e3401e85db00d2044c0a94069864200842c68ab1004608041a68473047a1fa41bb405b80b60f545a3806881db03bc7208b91089619c402d406991c22c0202dcd2903fa344c62989a505d2050c460805b188632041e1401b823a2ac404588870792225c44c804b004a38ac5598df30042008c00f8ab70266006c57080ed02260cac30b850f142e31d44f9858d055a01a465c82a3039600aa0a9cc7511d221dc0c1858d0d69006e37e863b02b6390462b8ddd0322001400f81fd19ae19d450b818b01e2143c6618703003604fe4098b1303be093c15441339562022c44380f11559047e65e8027191504760458ab1110e0f24025811d023e022c55888870042008c07785b5085e0e6a08fc3c501da13e430b411d9562221c26a818a8117022c08e802519322aca08ecab10042008c372842f0735022e0258025156632645d78ab10e0e091c4f6404b803e226c55880bb00962adc1d483ad0e0e0c8439c8279090e022c4b482f115a9012e55b80251566226c55880bb01de0d441e4801f0e0e285c6ce8cf30e722cec4c1858d0642120c13c8c990d8e044c2438385077a0ab445040259562007c2c8807f085a012c012811302460474090840f07d61c1c360889b090e047c55b4025804a008c558842d004232641cd8ab1085a00940258c9907920c7c3838133003e164444d8353069e0864151806913d6143c3b4413396be2984018850f0d82007c216859100fe0c7c0888ab7081e0f840348874823f1ce413c404b804a007c558842d00fe16441008baf023e009400f8ab1085a07f403f85911136221c5af8a61006200ec1be813f155a1bf45ed88770096103c1f0807f04020b246c4411f823e2ebc00f85910246047420783eb193205dc2288aad0dfa27b428783cd14c1047e08f8baf07f632640bb81b508a2357208fc11f0e0e04cc27084e50389047e5d78177063e1c1c0da406990ee083a025c07f0b220804208841707f207140bc815502a630d2012c01f085a07f403f8591040201a41f483eb063e101408f802501de1b5433b838d00620a8c1648c28804b007c21681fd00fe164418f84050222048c08f806907d60fa4012801f156210b403f8591063e1014091811f00d20fac1f4804b1136221c1c68a6102ee00c428782a30e0e35c443b820e80972ebc00f8ab1085a01fc2c8831f080a0444091811f00d20fac1168baf003e1644558870702661b8426a804b0ed108b60bb8707036900961de83c5113600941518235156e2ab450b86fd036a13643b4420f825e11f20dac9ed19e6325a0bbc4d509ce2982099c1b513d903a644889650d6d026e00f81fd0592020e1008730803f310c1168df3041e05dc5568007003e19d466183051b9a344c1818c3319ae370c09988b708420c1c6e780831cca2ac4555824d155e34a412b8209029607345d286530dca314c21789a50c0632240748e4109e22adc024823b156638b446b8ea31b76026c32083b51006110418a839b19ba147a12bc5df156d093624785df156d083e041820f02ee2ab400f8cc3000e279435b8aab0cea335c621896900d9083e0bb8aad19860c1400f8dcd000e344c0b68aaf1a52152446082a11979020e1158ab680db314c4d2830a803f01b40a581cd174a007c0bb8aad0dfa2adc5c589e9175d01b62ef8ab6803f2aac1168ab1008e001c00f806d0412123c1078aaf15662ac4295835111fe36ec1e3406d8bbe2ada00fc22d1562011c5598007003e194c04189691482225c1a4820f155e0b2443581fb05b1007e1168ab1049a08b45588021003e05b44f2806c849b36bc557417782ee08ac55b417788a22acc555826705b62adc2ef8b8b035e012410485a31b42348c4ed817e82572ab416d812b02ed08b64488338843f2ac4448833883d3113463141a5956225945b9891b015e16c41268ab116e6)) (q (ReplayFast.packedGroup 6 0x160c14985d10a1e09ac13880251c5610b4192802d076e33ca016c061155610b41928093018e043429a402580162abc03082010b1a2aac149826b0ba2005c31d8e4101ce344c1828303022e323c21d80b3059202947598299050a2fcc55a8c57056e37cc0c4889116e626144c1819f1886181c4d0842f0212014c08580dc8033005c5558aaf0c7639046ee80e702d2344c1828303022e323c21d82850b1a0a641e3804d059202945f98ab5040220ec42c8231090e01dc327850f1b5a37cc5fd84d7056e38ac03f842d07c2031c04c8cc10139001638380c302d201840058aaf1556001417d8075181a367443a889b0a1e2ad444b858d03160a64054802d00320092016caab0316005c1e382a70c2e02340c2831b015e12ec0dd82af005900964228024800b0184005808500162abc555806102d2163414c8983130a1a241008017156a0b240d58c99078e25a415980bb113621c401b8004810b30346ce88751136143c55781690402005c555858d03160a6416481ab1a320f1c01b82b307110016002808280eb002c5578075002e2aac55a8b3f011901d655a8aab167e0092030cb8b00ea0184104843d0bc101d61648aaa80c301841158ab480c301846ee8aab01ce354c003800b04ee045c647843b014a2abc0be889b142e2e2c6cb8a3f050a3a8c2a48d13004e34a400b8e410c7606bc2d1824317e62ad47328237156237cc0c583c717f6018c1538617014638ac0c2831b062a33640dd819511e6335c6618b9700720892031c07f064a051c60c4061814a088a00dc3c705023052005c00b15560b245c58a17156a31dc05289e880271c1c409874880170184003858d15560b240488ccb027201cc0588015002602cc55a80631562002c02681c1012e081c00d8a17091a1ef44f985d11786143c1718899013633f45554061800e163455582c90122332c09c80b1014a2ad404b800b040e006c0318ab10dae285c0e389f3010a174415e848b17860b8c0b08899175a1a5403a8b9310f601845f44085942e2aac0038097156a006c16480910162002c0e389f30a1e00a40e481bb039601cc05980a500c62ac402681c10dae04cc055889b13d226144c18085103e01d2042c18501360212055cab115560b940c5849f1506311c0c2808481370c84303849d03d22bf2048c00715560b24052809700c62ac4005804d156a006c50b8091039607240c08a39090e03c404d883b0b1a081c2e8821503de03140ab83ba813704cc03b850f0b0502460038aab012e018c558800b156a006c50b80911afa36644f9850f009a20ec00381c1040e0b2417a82c30ba204cc03b819704f2213419081bf03650246555800b040e019203bc48700ee193a03ac2a5017a26aa036c00701f6043a005c0071a26335c1af800b156a2aac164802700c62ac4320801b1be61b5c50b80a502863a8c04b8c53015a14840a48c3302360c1c6e7806d008600a46ee4043955602b475980170c7639047328007040e0b245fd80a3062a256c3f588f3172e304c13487cf1d8a3b1c0d184cf099a010c1ff894501ae321c715807f04fa10b4614809101b211a40638031053a157414f406d99ae330c5558c4300d9006e0318ab115562ad40fe80750036335c689800b06be37cc36b8a17004e02b404b81030292330c1828dc3158a1e9c26582d3060e373c080801703fa344c66b802719860c1456287a702ce057c0b28aab037a0a346a9809b015604fa080c1071bba2fec732801715562ad408180ad1d661904751863b12b61fac2698315020204bc13e8e2b190e39040c941019bba005c0fe8201155616343648285078e19047518671150618ec15684870202286c2168e2b028230741e98069033904062438e65040e2aac164801703fa16347598ea303820a8c720831b11e6185c5cb850f182627c41348ec51d8e27ec23984cd000633ba03ac01b19ae005c0318ab115562ad40fe8d1306be1904751863b055a37cc36b8a171a4e12ac6a980270592081c0568097020639940a48cc3060a370c56287a709960a34645827505a622dc0148ddd12b61fac269831500ea38ac03f8c29090e009c0fe8d13191639945558097040e0b242c68eb3156219047518df31bba256c3f584d3062a01d4715827d085a0c945088e4111e62e5c60982691d8a307423981db19cd01d66f98ddd12b63994759801703fa3a8c558819904ba17a47628ec7172e273c2668c1307461f3c60581a311ae010c48e894480370ab40318ab115562ad400d84ab040e013c03280ad05ea072c0c0845f090e174409988ff164627ba00dc16904022aac2c686c9156a2a0c0b3816500c62ac403a868b12d232ac14280ad085e0f1c0ea82a7003601940fb81cb03e602ea03ac2fb00c62ac4027816904022aac2c686c9156a0ab4080826f04aa2b5407789ef00ea121c22a885880eb013c03a855e8203018c5588aab05f6013c0b482010b1a1b2455a8671002e2a0c15681d7090e01d40448ad501de27bc2258b2312360d9c1e340759556070c0e5818500ca1a4c012406380ea2ad201ac0350202018a03ac1510dea224436b8a17002e35844f6898310120a3c54180750bde171441e8bc5122e313a0a8caab03fa025a0a6c09715550526003858d040e0b241108097032a261c3ab874905f2204c22b414382c6153c50b881f002e0f8c33483468283) (ReplayFast.packedGroup 6 0xd455b8023008600a201acab1008d00a606380130051008e03d8ab6803311b40b7831b0bb1002e18d832700162aac01280230bb2024c07480b301ce02ac2e280630132246c06482ad00860d9c1518d81024e0e6a005ceb3155637cc020837b02b63774732802501e20c6c0118641064a38ac19083271c8218ec0278c5700f200d455580b301d2024c4d280250a921a4434a86930976310c00c80b9016a215c49f800b11f208cc68683d2806b1ee40348285054d002e555808719ae015c6898c331a5200d422e895b19ea00dc0058b97074e2a8c3e082510aae3a8c4a24079815e037a031c6950d26026202fcaab00f2091400482091b0101065558ab1000a008c19283210636013c0208aab000a340c19280dd15650106556812b01ea00ec16d804100be07fa027caab000a340c559809300562ab45558ab3000a0374681402b95561764098807302520a8a011caab031e00aa010c02115562ac400280f11a0500860028aab1562013c68180471566282401081fb15560d4427c81470b5e14ac68182fb009e05a40318dbb01f20b5c01183ff054e029c4228413011220d4071408995562a5c2e380c1011103c61928dde81c72bec56a4089887203f2011c0e90111008655883510046008408880e280fb2acc03e8a3c8093004c02440ef80260512074c0130879007e009801e81cf004c0d640df8026007a06ec0130091036e009826281b3004c0a740d780262e2a02dc01300b50356009823a81a3004c0f3405d80260172067c01304bd031e009825a818b004c12c8ab68187004c11c40bd8026074a05dc013043502e600987a4816b004c12040b380260a5a058c01303a102ae00981d88153004c0b640a580260fba051c013035d02760098d651571026e00982288133004c10e409780262582049c01316d502460098684811f004c109408d80261a02045c0130f7d02160098ad71571020e009820c80f7004c2ef40778026178203ac01303e101c600981e480db004c0f540618026078a029c01303c10146009848e8097004c0e740438026073201cc0130295002e5598e2b09ee002a01bc11d156500d66898aaf1a52152402540338ec61d4c55682db01fd00761a08951073500664e48114802b01140c280351b65004e00981fd012e2aaa009c01d156e004c42d8ab512ca00545598043155600cc37a803700662ad40098891003a0054559880105aa2abc00c80d4806f081c2ea84c10b8a23e448a827f05f202b435c4033803a33e4555401d800a2ada009cab7000a2ac455b80151566010c2c68aab089a0d4400982070baa0ebc26086f5003a004c2ea8aab09d22fb200ecd03015a2abc0ba86b9020a12f402880330e8e13440998ae880273acc55a81fd1a2600545598ab1008e335c1af86f10cea19046f98ab70c7639047158aab1d46399407b8a171bba056c62b83150baa130400e8c530a4230cc00c8aaf1a4e1b5c40988c1002623d43ab81851906085c67a87c117f633640058b97019e00e4661822101f6033200ccab501be13e41a88aab156e005455980f70316010c0fe858d0532006404183c7006e023430b8a89064e0c6c0398b6f02e50076378807a802b00942268aab03fa01fc021858d09f2182c216832515fa04bc00a8351028e007406f8024803b0f840638123040e027200ac025089a182c097832509f22bf42c68459155610b403f8043002a00441ab8031072204840204015804a1134305812f064a13e457e858d08b22aac216807f00860f840638123003a0054047401d955610b403f8025089a182c09783e1018e007455883250b1a116427c82a308461bdc24f8ab5004a113402181fd0b1a2aac48d8bdf1a9e034400c8aae803b2aac4fb8aab03fa014c03f804307d20fac00e4053955601fc021820b00a60f6c1f0405393ee2aaa026c0ef1519010e1648aaa8067173c0ac81ee805b13e40c54029887a25940b581b0804f02e40024025800a2ada00cc2010355002e31d8cc6801304dc16d8b0f153500167518025001237cc005800519ae04940308d29155e005c5558007050a009c6898ab50a9216341af8dab05321e6c06d8bf302e2230467a801900122ac46618033000e330c0308025156a088455580fb142e005c01482a3011a0abc59f8ca719e100a600380708033370c08f801901e63032013c061156a001c5558ddd0052025a012cd53000e002c0308207155602b413b8117191e00246f98d13000a05c404588b719ae04941838dcf155e399455a8ab1002e3a8c142858d1d660a645f980190052305c5568069183a044a00ccddd0085002655589a50016001466b8061155e002438380c28013354c013800705920bc40568d13156a399413b84571122045c385818902e2323c4c289831d4604f40458b2d050a163425b8c53029a3acc14c849317e637742528e41033e310c2178a4f03aa11fc60e839d001100160028019155603a44254019800a37c455881691a26002c6948aaf0a921db40308a171556354c0568ab504ee04644488ea3022e2ab46618b610b1a0a146478493130a260c14c8bf3095e37745968c430212010a002c06100162abc00b8aab000a2ad400c81a7110e254455680b5023100660b4800500c22ad4751800b155e2aac142858d0592354c1008a171bba025c052804d016601b46618019055a02c4039857d0cce))) (q (q (ReplayFast.packedGroup 5 0x2acc03f80ad059200445558ab3085a28242cf800100fe005c05682c9155e033c19e811102462adc57e85c50cc21b0410284df09ba0ae2008c3ff0c0d003e5558ab3085a01fc1648618801b2aac55980ad1449002e55580ad0ba60bdc2794009956a00245558ab3085a005c557839b018a2ac2004caab156610b405682c901a5000655b8aab003e0094011800b05b60024000888d0076003403980ed092d0036555813705b605fc06e81a88013002404b8aab03fa008c006805f0042002c511801f004a0b6c1048043007201c460887050976324c1558c4b0c6a04ec01e861904f601cc0bf80cd025a02543ab8d2c8013002c06c8061097600240218b4c80132aac012800b003e03640118061192612ec09d803b04f621dc0fe800d00be3604004854300e60334050802e801b2aac00581fd004604dc16d8025003e008455780cf00a202a406185f31b02018425d8ce5105a324c0bd813b001a004c013400d855a0252005caab03fa008c09b82db004a13ec00f8ab7001e0094006844f0016008c55b813709f60c6c5f180a2801f2abc0678051015217cc6c08877105a03840bd80db00a9003600f8ab701ba2aac012812b1556007c0fe800b00462adc012800d0bb20a8c4ed85a301450036555800d001d002e5558ab7003e00940058073001e2aac0058ab701b2018425d887703fa008c02f81370b322ac401284fb005200ec0088aab004607f409b859910ee2adc06c8061001600a401d8081004a007c55884bb06a213ec01082b50056006418d8bd30b462d145658617086a03bc21380d107da2d741e88919122600cc31681b9108e0774325854110161ac2008c5bb003a02fc03487b8801f003c00880490e6d00a604084bb004a008c27d801f12a219dc2b086ed011e24041bb401d9556009400f8ab1156e036403084bb06a221dc011801d054e00b407080851b01002e5558025003e2ac455b80d900c212ec1a8806d03fa008c02f813705b6002402e85a304da03bc2b083c71556007c01284f90016185a011caad003e037455b401f803e2abc02d80a8803f2aac559859f00fe007c09a826d156e03a4003823f0536017200fcab7003e008401186f1006a0bc4014403581d22ac44b2809d04fe224402c401f8fde007a014caab00462acc014884501bd00a6555842d1556009406a839a8047008c5558ab3155a167c03f82670011008e557805b015100860108aaf00a2033c02d809080432adc5558029156610b403f82fb004600e402180510412008460880e90156031c051887f0136168c19382b1080a171403e8419054e2aac0148ab300fe008c01c80430d2e25942fa4029804a) (ReplayFast.packedGroup 4 0xb41ff8ab50002004c05682c9155e041435c82f700061734007801b054e005400c8ab70dae018450b87490106230a00ccaab15620d44008802d156a0ffc0018001015a0b2435c82f70b9a003c00c801b054e011455b8ab106a22abc06780770096014c36b885f174a188a00dcaab015a0b245aa401995562ac41a88011015a0b2401683ff00cd003e55580070592006a001caab156a000405682c90d720bdc558835109f20044003801908660074555801100162ad40008007003210b455882c9015a0ae415f800f0d720b9c1a8802d06360dac15180730c8e000c555842d05ee0b9c558835100de0a2c05285a507e6145419b86c10669000e1538045003e2aac5588351002200b415381850006002455780cf07e60fc40fc829503ea057428a82910d820134139849f1aad007e052806b01d613a41df401d8036185a00ccaab00222ac405682c906a200b41ff8066802f2adc05d863504c1004e55582c904c90046009817b155a2ad4008401395562ad41648da10023035455b400b955600441ff8aab031e1e64072800b00022ad2005caab015a0b2400584f30d72173424e84f906420032008caab016e2aac0048ab1015a00c406589cc801f2aac1648203031a0ae2006caaf019e02c457e40099556003c004837f07060da41bc800d156a)) (q (ReplayFast.packedGroup 3 0x3182001caab155e00240098003015a0b240078105156a00540d0832f019e0a0c01f401589de2aac5578013000602b4164800f020a006427c8011002a0c8430b812115f900565558aaf0012004c00180ad0592003c08283ff002a2abc55b80bd002e098403a80c30c6a0db200cc0cf10ee005c03b401595560b240648066801f2aac27c8203040a108c008800b12460c6c30b8661001e0ffc0908afc801f2aac008800b09f2080c102842312460c6c30b8661001e048457e400f9556002400180ad0592032c03340039556002c27c8011015a0b245588351005a0ffc00189230636185c5aa83c680072aac55883510022) (ReplayFast.packedGroup 2 0x2ad455b800315560004681800480072aac00180ad000e0b245578ab5000204d455b80d70492022c2d1809f000a002426d84ed0901002615c84eb08f9000e0018005156d000e55580ad05922abc067800b002213e455a80010006061c17a8065094202c41048355063602340068be3044e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400081000840000000080001000000000000060044020000820000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400081000840000000080001000000000000060044020000820000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400081000840000000080001000000000000060044020000820000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 59, 77, 86, 90, 101, 102, 156, 175, 210, 215, 228, 235, 250] 0x400081000840000000080001000000000000060044020000820000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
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
    exact (j10.mp hpred)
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
    exact (j3.mp hpred)
