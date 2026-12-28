import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x5a034)) (.fork (leaf 0x14227c4d897) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xfbdf03de)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xc4581300)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x108a0f) (leaf 0x12c651278)) (leaf 0x1d239c63867)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ea3545a895)) (.fork (leaf 0x1762bc568ab) (leaf 0x2b9))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x111e1c436)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xe05b9370)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x144e82502)) (leaf 0x1ee3cc69873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x132834)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x123816)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x1408d0)) (leaf 0x1f23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x11a804)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x11e635270)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0xe615c29813) (leaf 0xecdd2254)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x1a625449883) (leaf 0x152e9e28e)) (leaf 0x1ee3cc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(filled h 25 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 35 4 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(prev h 27 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(prev h 42 4 (by decide))⟩,(up h 121 [123, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 31 4 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 73 [74, 65, 105] (by decide)),(inc h 46 4 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x18620c21803)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1025fd260)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0xcbd9031e)) (leaf 0x1ee2e45b837)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x133e604be)) (leaf 0x3d8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ba354668c5)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11762744c)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xe65c5388)) (leaf 0x17e2bc4f83f)) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x149e8c516)) (leaf 0x1fa3d4798b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1558fa))) (.fork (.fork (leaf 0xe619431843) (leaf 0x10d613266)) (leaf 0x1e635469853))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x12589a)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x1021fc3783f) (leaf 0x13ee76282)) (leaf 0x1de39c6786f)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xbcd722e2)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x125e44274)) (leaf 0x1ea39462865))) (.fork (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xf4de2258)) (leaf 0x1101c7)) (.fork (.fork (leaf 0x1ae2dc4b893) (leaf 0x14a864)) (leaf 0x2023f47d8dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 23 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(prev h 7 7 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 37 5 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(prev h 43 7 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 63 [64, 55, 31] (by decide)),(inc h 40 6 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 33 5 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 19 5 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩,⟨⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 126 [125, 128, 110] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x610a212422843084)) (.fork (leaf 0x1be27c4d81f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xff5f73ec)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xc7d8830e)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13065927a)) (leaf 0x1ce38c53867)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1de39c578a7)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x114e2226a)) (leaf 0x1ae31c4b857))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0xe3dc024e)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x1448d8)) (leaf 0x3e87a0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0xee19c2b847)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1538f6))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x10a60d418)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x124818)) (leaf 0x1f62f45d89b)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13be70280)) (leaf 0x1da3946686d)))) (.fork (.fork (.fork (.fork (leaf 0x101127) (leaf 0xb7d68236)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x12263d272)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf0dda256)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x3283504e09812a24842014) (leaf 0x1576a7290)) (leaf 0x2023e4748b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 6 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 36 5 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 28 6 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 39 7 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 0 (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 32 5 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 47 6 (by decide))⟩,(up h 124 [128, 116, 92] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1c22844f821) (leaf 0x150870))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x131832)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x122814)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x136e664ca)) (leaf 0x1d239c72869)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ea3cc728e3)) (leaf 0x1de2bc5382f)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x11a62d26e)) (leaf 0x1f23646a859))) (.fork (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1298a2)) (leaf 0x19a324628c3)) (.fork (.fork (leaf 0x16224446889) (leaf 0x14685c)) (leaf 0x1ea3946a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x2023c440871)) (.fork (leaf 0x1622a452889) (leaf 0x15787e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x10fe18268)) (leaf 0x1aa34c62855))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0xdd5b324a)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x141e7c4f6)) (leaf 0x1ee3d479873)))) (.fork (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xc0d7a2f2)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x128649276)) (leaf 0x1d239c718c7))) (.fork (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xf8dea25a)) (leaf 0x1d234464889)) (.fork (.fork (leaf 0x1722644a889) (leaf 0x15eeb656a)) (leaf 0x2023fc60881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(prev h 38 4 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 27 3 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 12 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(prev h 41 5 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 34 3 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩,⟨⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨⟨(up h 76 [74, 68, 92] (by decide)),(prev h 49 7 (by decide))⟩,(up h 128 [127, 96, 64] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x72064)) (.fork (leaf 0x1be2844f897) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xfe5f525e)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xc658523e)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x13d84a)) (leaf 0x1ee39c718c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1762b45588b) (leaf 0x63e))) (.fork (.fork (leaf 0xea1b432825) (leaf 0x113e2026a)) (leaf 0x1be35c69857))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0xe2dbe24e)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x145e84506)) (leaf 0x1e638c69873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1528f4))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x10960b414)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xd55a3246)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x13ae6e280)) (leaf 0x1e23b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xb5d64234)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x139842)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xeedd63aa)) (leaf 0x19e324638c3)) (.fork (.fork (leaf 0x1aa2644a893) (leaf 0x148860)) (leaf 0x1ee39c5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(filled h 49 (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 6 3 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(finish h)⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 28 4 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(prev h 42 6 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(inc h 39 5 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩,⟨⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x19222424809)) (.fork (leaf 0x1822844f891) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1035ff260)) (leaf 0x1de344678c7))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xcdd94242)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x134e624c2)) (leaf 0x1e23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1a233c668cb)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x118e2a26c)) (leaf 0x1c23646a859))) (.fork (.fork (.fork (leaf 0xae15429843) (leaf 0xe75c738c)) (leaf 0x19631c61883)) (.fork (.fork (leaf 0x14224447889) (leaf 0x14ce9228a)) (leaf 0x1ea3cc6a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xd219c32863)) (.fork (leaf 0x15229c52889) (leaf 0x15687c))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x10e615266)) (leaf 0x1b235469895))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xdc5b124a)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x20220438841) (leaf 0x140e7a284)) (leaf 0x2023c4778e9)))) (.fork (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x11d88a)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x126e46274)) (leaf 0x3d0760e81ca38852064))) (.fork (.fork (.fork (leaf 0xbe15c23817) (leaf 0x12d8aa)) (leaf 0x1d232463889)) (.fork (.fork (leaf 0x1422644b889) (leaf 0x15deb4566)) (leaf 0x3fc7d0f61dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 23 6 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 8 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(prev h 37 7 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 15 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(inc h 44 6 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 26 7 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 12 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 64 [56, 32, 128] (by decide)),(inc h 41 3 (by decide))⟩,(up h 120 [119, 116, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 33 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 43 [47, 35, 11] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨⟨(up h 76 [75, 80, 68] (by decide)),(prev h 49 5 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x1005f93f0)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xc9d8c240)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x132e5e27c)) (leaf 0x1ee39c53867)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1722dc5a8b3)) (leaf 0x17a2c45688d)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x13683c)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0x128820)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x148e8a512)) (leaf 0x3e87b0f41e638869072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1548f8))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1338b6)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xd8daa248)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0x1021f43685d) (leaf 0x13d673282)) (leaf 0x1e23bc738cf)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xb9d6c236)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x13a8c4)) (leaf 0x1e639c718c3))) (.fork (.fork (.fork (leaf 0xbe1642b817) (leaf 0x12c828)) (leaf 0x1ae33c63847)) (.fork (.fork (leaf 0x1ae27c4c897) (leaf 0x159eac292)) (leaf 0x10ea1b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(prev h 22 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 37 3 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(prev h 43 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(up h 62 [64, 54, 46] (by decide)),(inc h 40 3 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩,⟨⟨(up h 75 [76, 79, 107] (by decide)),(inc h 48 4 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x14227c1081f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x105e04406)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xd1d9c244)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x137e684ce)) (leaf 0x1f23a473869)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xb1d5c2b6)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x11c63126e)) (leaf 0x1ba3546685d))) (.fork (.fork (.fork (leaf 0xe616c2b853) (leaf 0xeadce252)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x15069928c)) (leaf 0x1f23dc798d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1da3345688d)) (.fork (leaf 0x1d22c454889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x110e1a432)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0xdf5b724c)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0x15224444809) (leaf 0x142e7e4fa)) (leaf 0x1f63dc798e3)))) (.fork (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xc2d7e23c)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x12a64d276)) (leaf 0x1ee3a4738c7))) (.fork (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xfadee25c)) (leaf 0x19e3346588b)) (.fork (.fork (leaf 0x1b22e44c889) (leaf 0x1616bb296)) (leaf 0x7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 24 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(prev h 38 6 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(prev h 0 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(inc h 45 6 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 27 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(prev h 41 7 (by decide))⟩,(up h 121 [123, 125, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 34 7 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩,⟨⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨⟨(up h 76 [68, 92, 108] (by decide)),(inc h 50 5 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x5d03a)) (.fork (leaf 0x1be2844f89b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xfcdf225c)) (leaf 0x1ba3346588d))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x11f80e)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0x1021c436869) (leaf 0x12d653278)) (leaf 0x1de39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x15e2b45582b) (leaf 0x2bd))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x1358ba)) (leaf 0x1b235c63857))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x12781e)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0x13623445883) (leaf 0x145683504)) (leaf 0x1f63cc71873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x108e0a264)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xd45a1246)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0x13a66d280)) (leaf 0x1d239454869)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xb4d62234)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x11f637270)) (leaf 0x1be33c4f85f))) (.fork (.fork (.fork (leaf 0xe616c29813) (leaf 0xeddd4254)) (leaf 0x1aa33462845)) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x153ea028e)) (leaf 0x1ee3cc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(filled h 28 (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(inc h 35 6 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(prev h 42 5 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 31 6 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 46 6 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1322240c809)) (.fork (leaf 0x1c22844f899) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x102dfe260)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x121892)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x1346614c0)) (leaf 0x3d8770e81ce38853066)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1be35c678c7)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x117e2844e)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0xa213c26811) (leaf 0xe6dc638a)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x19e2bc4780f) (leaf 0x14be9028a)) (leaf 0x1ea3cc728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xee1cc2b853)) (.fork (leaf 0x16e2bc53827) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x10de14266)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0xdbdb024a)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x142854)) (leaf 0x1fe3bc678af)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xbdd742e6)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x126645274)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xf5de4258)) (leaf 0x1a232463889)) (.fork (.fork (leaf 0x16e27c4b817) (leaf 0x15d6b3294)) (leaf 0x2023fc7d8ef))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 23 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(prev h 37 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 29 5 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 15 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 71 [87, 103, 7] (by decide)),(inc h 44 4 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 119 [127, 103, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 33 6 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨⟨(up h 75 [79, 91, 11] (by decide)),(inc h 49 4 (by decide))⟩,(up h 127 [128, 125, 119] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x640a813024043084)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xffdf83ee)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x120810)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13165b27a)) (leaf 0x1de39c53867)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1622bc568ab)) (leaf 0x1da2f4568ab)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x11562326a)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0xe45c124e)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0x148689510)) (leaf 0x3e87b0f41e634859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xce19431843) (leaf 0x10ae0e41a)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xd7da8248)) (leaf 0x1f62f45d83b)) (.fork (.fork (leaf 0x104a07) (leaf 0x141852)) (leaf 0x1fa3b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xb8d6a236)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12363f272)) (leaf 0x1e6394718a3))) (.fork (.fork (.fork (leaf 0xbe1642b847) (leaf 0xf1ddc256)) (leaf 0x1ce33c638c3)) (.fork (.fork (leaf 0x13e2644b893) (leaf 0x149862)) (leaf 0x1fe3ec798bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 22 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 36 7 (by decide))⟩,(up h 115 [119, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(prev h 43 4 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(pinD h 40 0 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 125 [127, 121, 93] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0xbe16c0f81b)) (.fork (leaf 0x15629c51883) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x105603262)) (leaf 0x1de37c6784f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xd0d9a244)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x1376674cc)) (leaf 0x1e23a473869)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xb0d5a2b2)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x11b62f26e)) (leaf 0x1c23746a8cd))) (.fork (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xe9dcc252)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0x16228448889) (leaf 0x14f69728c)) (leaf 0x1ea3545a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x2023f44087d)) (.fork (leaf 0x1d22a452889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x110619430)) (leaf 0x1ba3646a895))) (.fork (.fork (.fork (leaf 0x107145) (leaf 0x12689c)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x14267d4f8)) (leaf 0x1f63d479873)))) (.fork (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x11e80c)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x12964b276)) (leaf 0x1de3a4738a7))) (.fork (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12e82c)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x1722844c889) (leaf 0x14b8e6)) (leaf 0x5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 24 3 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(prev h 38 5 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 0 2 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(inc h 45 4 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 27 4 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 3 (by decide)),(pinD h 13 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(prev h 41 6 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 34 5 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩,⟨⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 50 1 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x79072)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xfedf63ea)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xc758723e)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x12f65727a)) (leaf 0x1ce38c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ea3945a8a5)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xda19422825) (leaf 0x11462126a)) (leaf 0x1ee35c63897))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe35bf24e)) (leaf 0x1822fc5789f)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x146685508)) (leaf 0x1e634c59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xea1942a845)) (.fork (leaf 0x16a2b452825) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x109e0c416)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xd5da4346)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x13b66f280)) (leaf 0x1fa3b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xb6d66234)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x12163b272)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12b8a6)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x1aa2d44c895) (leaf 0x1566a5290)) (leaf 0x112a23))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 6 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 36 3 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 28 5 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 42 7 (by decide))⟩,(up h 121 [105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(inc h 39 6 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(inc h 32 3 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 74 [76, 90, 106] (by decide)),(inc h 47 4 (by decide))⟩,(conC h 8 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x13e25c0f817)) (.fork (leaf 0x14227c48821) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x103e00260)) (leaf 0x1de37c678cb))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xced96242)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x102175) (leaf 0x13666527e)) (leaf 0x1d239c728c9)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ee3cc6b8d3)) (leaf 0x1de2c4578a7)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x13783e)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0xae15429813) (leaf 0xe7dc838e)) (leaf 0x1a632c61883)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x14d69328a)) (leaf 0x1f23d46a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xea1cc32863)) (.fork (leaf 0x1722a453889) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x134838)) (leaf 0x1ba35469855))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xdcdb224a)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x14167b4f4)) (leaf 0x3c4770ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xbfd782ee)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x13b846)) (leaf 0x3d0760e81ca388620a4))) (.fork (.fork (.fork (leaf 0xee17c2b817) (leaf 0xf7de825a)) (leaf 0x1d232462889)) (.fork (.fork (leaf 0x1b22644b889) (leaf 0x15e6b5568)) (leaf 0x2023fc78881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 23 7 (by decide))⟩,(up h 103 [101, 111, 119] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 8 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(bitC h 57 0 0 (by decide)),(inc h 38 3 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 15 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(inc h 44 7 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 12 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(prev h 41 4 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨⟨(up h 76 [75, 68, 108] (by decide)),(prev h 49 6 (by decide))⟩,(up h 128 [127, 120, 64] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x12620c09803)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14e86c))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x1308b0)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x108139) (leaf 0xcad8e240)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x13365f4bc)) (leaf 0x3d8770e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee3cc5b8b3)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x116e2626c)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0xe5dc4250)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x14968b514)) (leaf 0x1f23d4798b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xb215c2a853)) (.fork (leaf 0x16e2bc538a3) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xd619431823) (leaf 0x10ce12266)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0xd9dac248)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x1021f42e83d) (leaf 0x13de744e6)) (leaf 0x1fe3bc738cf)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xbbd702de)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x125643274)) (leaf 0x3c43a8730e41c630851062))) (.fork (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xf3de0258)) (leaf 0x38c3986b0c818e30843046)) (.fork (.fork (leaf 0x16e27c4b893) (leaf 0x15aeae292)) (leaf 0x110a1f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 3 (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 37 4 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(prev h 43 6 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 11 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 62 [64, 46, 30] (by decide)),(prev h 40 4 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 33 4 (by decide))⟩,(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 19 3 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨⟨(up h 75 [73, 79, 91] (by decide)),(inc h 48 6 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0xee19c1b827)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x106e06262)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xd259d338)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x1386694d0)) (leaf 0x1d239c54869)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xb2d5e2ba)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x1388c0)) (leaf 0x1c237c6789f))) (.fork (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x12a824)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x12e25449883) (leaf 0x14785e)) (leaf 0x1fe3dc798e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x2b5))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x11161b434)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0xdfdb824c)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x15226444809) (leaf 0x144681286)) (leaf 0x1f63dc79873)))) (.fork (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xc357f2fc)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x13c8c8)) (leaf 0x1ee3a473867))) (.fork (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xfb5ef3dc)) (leaf 0x1da334658c5)) (.fork (.fork (leaf 0x17627c4d893) (leaf 0x161ebc576)) (leaf 0x4e01c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 24 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(prev h 38 7 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(prev h 0 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 27 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 42 3 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩,⟨⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩,⟨⟨(up h 77 [79, 73, 93] (by decide)),(prev h 50 6 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x5b036)) (.fork (leaf 0x17e2844f89b) (leaf 0x14c868))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xfc5f13e0)) (leaf 0x1da374668cb))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xc4d82302)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x12ce52278)) (leaf 0x1d239c53867)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x15e2b45588b) (leaf 0x2bb))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x13583a)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0xe0dba24c)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x145683286)) (leaf 0x1ee3cc59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1328b4)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x123896)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x139e6c280)) (leaf 0x1d239464869)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xb4561234)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x11ee36270)) (leaf 0x1fe37c6789f))) (.fork (.fork (.fork (leaf 0xe616c29843) (leaf 0xed5d3254)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x16625c49883) (leaf 0x15369f28e)) (leaf 0x1ee3cc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(filled h 26 (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(inc h 35 5 (by decide))⟩,(up h 115 [116, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 42 5 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 39 3 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 31 5 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 73 [75, 65, 89] (by decide)),(inc h 46 5 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x12222408809)) (.fork (leaf 0x1822844f899) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1025fd3f8)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x121812)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x13466127c)) (leaf 0x3b8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da394668c5)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x117e2826c)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe6dc6250)) (leaf 0x2023045c8b1)) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0x1458da)) (leaf 0x1ea3cc728d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xbe16c2b853)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xe619431823) (leaf 0x10d613424)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xdb5af24a)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0x1021fc2f83f) (leaf 0x13f677282)) (leaf 0x1de39c5786f)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xbd5732e4)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x125e44486)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xf55e3258)) (leaf 0x19231c62889)) (.fork (.fork (leaf 0x1ae2dc4f897) (leaf 0x14a8e4)) (leaf 0x3f47d0f41d83705e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 23 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 37 6 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 15 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 63 [64, 47, 31] (by decide)),(inc h 40 7 (by decide))⟩,(up h 119 [115, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 33 5 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 49 1 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2402803004003004)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xffdf825e)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xc8589310)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x130e5a27a)) (leaf 0x1de39c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ee39c5b8a7)) (leaf 0x17a2b45588d)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x114e22442)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0xe3dc037e)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x148689288)) (leaf 0x3d87a0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0xba16c2684b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x10ae0e264)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x124898)) (leaf 0x17a2ec4d83b)) (.fork (.fork (leaf 0x102a03) (leaf 0x13be704de)) (leaf 0x1da3945686d)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xb8569236)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x122e3e272)) (leaf 0x1e6394718c3))) (.fork (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xf15db256)) (leaf 0x1ae33c638c3)) (.fork (.fork (leaf 0x10e195) (leaf 0x157ea8290)) (leaf 0x1fa3ec798bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 6 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 36 6 (by decide))⟩,(up h 115 [119, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 28 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(inc h 43 4 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(prev h 39 7 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 32 6 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨⟨(bitC h 9 1 0 (by decide)),(inc h 47 7 (by decide))⟩,(up h 125 [126, 121, 93] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0xba16c0e81b)) (.fork (leaf 0x14e29451883) (leaf 0x1508f0))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1318b2)) (leaf 0x1de33c6388f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x122894)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x13766727e)) (leaf 0x1e23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ee3cc738e3)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x11ae2e26e)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0xb615429813) (leaf 0xe95cb252)) (leaf 0x1aa324628c3)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x1468dc)) (leaf 0x1ea3945a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x2023e440879)) (.fork (leaf 0x1722a452889) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x110619268)) (leaf 0x1aa34c4a855))) (.fork (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xdd5b3364)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x14267d284)) (leaf 0x1f63d4798e3)))) (.fork (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xc157b2f4)) (leaf 0x16a2cc51833)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x128e4a276)) (leaf 0x1ee3bc748e7))) (.fork (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xf95eb25a)) (leaf 0x1d236464889)) (.fork (.fork (leaf 0x1b22644a889) (leaf 0x14b866)) (leaf 0x2023e460881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 38 5 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 27 4 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(prev h 12 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 41 6 (by decide))⟩,(up h 121 [122, 125, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 34 4 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩,⟨⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 128 [124, 96, 64] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x73066)) (.fork (leaf 0x1be2844f81f) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xfedf625e)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xc6d8623e)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x13d8ca)) (leaf 0x1ee39c71867)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1da394568a5)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x113e2043e)) (leaf 0x1ae34c63857))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0xe2dbe37a)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0x15626c45883) (leaf 0x146685286)) (leaf 0x1e638c59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x20230440841)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x109e0c264)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xd5da4246)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x13ae6e4da)) (leaf 0x1e23b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xb6565234)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xda1ac2582b) (leaf 0x1398c2)) (leaf 0x1e639c728e3))) (.fork (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12b826)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0x1aa2d44a893) (leaf 0x1488e0)) (leaf 0x1ee35c5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(filled h 50 (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 6 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 28 4 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 69 [65, 77, 85] (by decide)),(inc h 42 7 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(prev h 39 5 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 53 [54, 37, 21] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0xba1540e815)) (.fork (leaf 0x1c22844f891) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1035ff3fc)) (leaf 0x1de3446784f))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xce595242)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x13f84e)) (leaf 0x1f23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ea3cc6a8d3)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x118e2a452)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0xe615c2a853) (leaf 0xe7dc8250)) (leaf 0x1a631c61883)) (.fork (.fork (leaf 0x16224447889) (leaf 0x14ce92522)) (leaf 0x1ea3cc5a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xda1ac32863)) (.fork (leaf 0x1622a453889) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x10e615428)) (leaf 0x1ba35469895))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xdc5b1360)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x14167b284)) (leaf 0x2023c4748b1)))) (.fork (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0xbf57723a)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x126e4648a)) (leaf 0x3d0760e81ca38862064))) (.fork (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xf75e725a)) (leaf 0x1b232462889)) (.fork (.fork (leaf 0x1722644b889) (leaf 0x15e6b5294)) (leaf 0x2023fc7e881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 23 6 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 8 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 29 7 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 15 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(prev h 44 6 (by decide))⟩,(up h 122 [121, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 26 7 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 12 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 41 4 (by decide))⟩,(up h 120 [116, 128, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 33 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨⟨(up h 76 [75, 68, 92] (by decide)),(inc h 49 6 (by decide))⟩,(up h 128 [127, 126, 64] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x11620c05803)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x130830)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0xca58d240)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x13365f27c)) (leaf 0x1ce31c53867)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea3cc5a8b3)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x1368bc)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0x1288a0)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0x14968b288)) (leaf 0x3e87b0f41e6388690b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xd619431843) (leaf 0x10c611266)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x10413f) (leaf 0xd95ab248)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x1021f43683d) (leaf 0x13de74282)) (leaf 0x1e23bc678af)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xba56d236)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x124e42274)) (leaf 0x1e639c718a3))) (.fork (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x12c8a8)) (leaf 0x1ce33c63847)) (.fork (.fork (leaf 0x1ae2dc4c897) (leaf 0x15a6ad292)) (leaf 0x10f1fb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 37 4 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(inc h 43 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 1 (by decide)),(inc h 11 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 62 [64, 54, 30] (by decide)),(inc h 40 4 (by decide))⟩,(up h 119 [120, 103, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩,⟨⟨(up h 75 [76, 91, 107] (by decide)),(inc h 48 5 (by decide))⟩,(bitC h 60 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0xde19c17827)) (.fork (leaf 0x15a2a4528a3) (leaf 0x151872))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x106605262)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xd1d9c336)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x13866927e)) (leaf 0x1d239c64869)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0xb255d2b8)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x138840)) (leaf 0x1c237c6b8cf))) (.fork (.fork (.fork (leaf 0xb615c29813) (leaf 0xeb5cf252)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x340580a012223846010) (leaf 0x150e9a28c)) (leaf 0x1f23dc798b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1d22e454889) (leaf 0x2b3))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x11161b268)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xdf5b736c)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x19224444809) (leaf 0x1438d6)) (leaf 0x1f63dc798d3)))) (.fork (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xc357f23c)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x13c848)) (leaf 0x1ee3a4738a7))) (.fork (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xfb5ef25c)) (leaf 0x19e3346584b)) (.fork (.fork (leaf 0x3605c0a01322584a018) (leaf 0x161ebc296)) (leaf 0x87))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 24 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(prev h 0 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 45 7 (by decide))⟩,(up h 123 [124, 121, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 27 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 121 [123, 125, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩⟩,⟨⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 50 6 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x6a054)) (.fork (leaf 0x14227c4d81f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12f82e)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x11f88e)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12de54278)) (leaf 0x1de39c71867)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762b4558a3) (leaf 0x2bf))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x11361f26a)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe25bd24e)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x15623445883) (leaf 0x145e84286)) (leaf 0x1f63cc69873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x152874))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x10960b264)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xd4da2246)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x13a66d4d8)) (leaf 0x1e23b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xb5563234)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x11fe38270)) (leaf 0x2023846f8a1))) (.fork (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xee5d53a8)) (leaf 0x1ca33462845)) (.fork (.fork (leaf 0x16a2644a893) (leaf 0x1546a128e)) (leaf 0x1ee39c6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(filled h 41 (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 35 7 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 28 3 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 69 [70, 65, 85] (by decide)),(inc h 42 6 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(prev h 39 4 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 31 7 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨⟨(up h 74 [73, 76, 90] (by decide)),(inc h 46 7 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x15222414809)) (.fork (leaf 0x14227c4c821) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x102dfe3fa)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xcd593242)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x134e6227c)) (leaf 0x3d8770e81ce38863066)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1de39c678c7)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x11862926c)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0xb615c2a853) (leaf 0xe75c7250)) (leaf 0x18e31461883)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x14c69128a)) (leaf 0x1ea3cc6a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x20238440861)) (.fork (leaf 0x1ce2bc53827) (leaf 0x185703604))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x10de14426)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xdbdb035e)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x2022043c871) (leaf 0x1428d4)) (leaf 0x1de33c5786f)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x11d80a)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x126645488)) (leaf 0x3d0740e51c431052064))) (.fork (.fork (.fork (leaf 0xee17c2b847) (leaf 0x12d82a)) (leaf 0x1b232463889)) (.fork (.fork (leaf 0x13225c4a889) (leaf 0x15deb4294)) (leaf 0x2023fc7d8df))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 23 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(inc h 8 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 37 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 15 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(inc h 44 5 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 26 6 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 33 6 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 43 [47, 35, 59] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨⟨(up h 76 [75, 74, 68] (by decide)),(inc h 49 5 (by decide))⟩,(up h 127 [128, 125, 111] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1005f925e)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x120890)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13e84c)) (leaf 0x1ee39c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x17a2ec568ab)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x115623444)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0xe45c1380)) (leaf 0x17e2ec5783f)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x148e8a288)) (leaf 0x3e87b0f41e638859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xbe16c2784b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x154878))) (.fork (.fork (leaf 0xce19431823) (leaf 0x133836)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xd85a9248)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0x1418d2)) (leaf 0x1da3345686d)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xb956b236)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x13a844)) (leaf 0x1e639471863))) (.fork (.fork (.fork (leaf 0xee17c2c857) (leaf 0xf25dd256)) (leaf 0x1ce35c678c7)) (.fork (.fork (leaf 0x16e27c4c897) (leaf 0x1498e2)) (leaf 0x3f43f87e0fb1d43685d07a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 22 7 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 115 [123, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(inc h 43 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 48 1 (by decide))⟩,(low h 125 [126, 127, 117, 109, 93, 61] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1c629c51883) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x105e04262)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xd159b244)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x137e6827e)) (leaf 0x1f23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xb155b2b4)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11be3026e)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0xb615c29843) (leaf 0xea5cd252)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x14fe9828c)) (leaf 0x1f23dc798e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722c454889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x110e1a268)) (leaf 0x1ba3544a855))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0xdedb624c)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x13224444809) (leaf 0x142e7e284)) (leaf 0x1ea3cc69873)))) (.fork (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x11e88c)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x129e4c276)) (leaf 0x1de3a473867))) (.fork (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12e8ac)) (leaf 0x19e334658c3)) (.fork (.fork (leaf 0x1b22844c889) (leaf 0x160eba296)) (leaf 0x85))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 24 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 38 6 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 0 3 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(inc h 45 5 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 27 5 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 41 7 (by decide))⟩,(up h 121 [122, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 34 6 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩,⟨⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨⟨(up h 76 [80, 68, 108] (by decide)),(inc h 50 4 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2102202402803004)) (.fork (leaf 0x13e26c4781f) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xff5f725e)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xc758730c)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12fe5827a)) (leaf 0x1ce38c63867)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x17e2dc578a7)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x114621440)) (leaf 0x1ee35c63857))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0xe35bf37c)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x144858)) (leaf 0x3e87b0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0xbe15c27847)) (.fork (leaf 0x1ca2d452825) (leaf 0x153876))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x10a60d264)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xd65a5348)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x13b66f4dc)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x11b806)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x121e3c272)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf05d9256)) (leaf 0x19e32463847)) (.fork (.fork (leaf 0x1aa2d44a815) (leaf 0x156ea6290)) (leaf 0x2023e4748d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 6 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 36 4 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 28 5 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(prev h 39 6 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 32 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨⟨(up h 74 [90, 106, 10] (by decide)),(inc h 47 5 (by decide))⟩,(up h 124 [128, 116, 108] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xee15c1b817)) (.fork (leaf 0x1822844f821) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x103e003fe)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xcf597242)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x136e6627e)) (leaf 0x1d239c728a9)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1d239c728e3)) (leaf 0x1de2c45782f)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1378be)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0xb615429843) (leaf 0x129822)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x14224446889) (leaf 0x14d693524)) (leaf 0x1fa3d46a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xde1ac33863)) (.fork (leaf 0x1d22a453889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1348b8)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xdcdb2362)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x141e7c284)) (leaf 0x1f63dc7a8f3)))) (.fork (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xc05792f0)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x13b8c6)) (leaf 0x1de3a4738e3))) (.fork (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xf85e925a)) (leaf 0x1b234464889)) (.fork (.fork (leaf 0x1422644a889) (leaf 0x15eeb6294)) (leaf 0x2023fc70881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 8 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 38 4 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(prev h 44 7 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 12 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 41 5 (by decide))⟩,(up h 121 [122, 123, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩,⟨⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨⟨(up h 76 [74, 80, 68] (by decide)),(inc h 49 7 (by decide))⟩,(up h 128 [127, 112, 64] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x14620c11803)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x101dfc260)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xcb58f240)) (leaf 0x1722dc53837)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x133e6027c)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f63cc5d8b3)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x11762726c)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xe65c5250)) (leaf 0x1fe2fc5789f)) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x149e8c288)) (leaf 0x1fa3d4798d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xba16c2a853)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15587a))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x10ce12422)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0x12581a)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13e675282)) (leaf 0x1de39c678af)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xbc5712e0)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x125643484)) (leaf 0x1111e3))) (.fork (.fork (.fork (leaf 0xae14c23817) (leaf 0xf45e1258)) (leaf 0x10d1c7)) (.fork (.fork (leaf 0x1ae27c4b893) (leaf 0x15b6af292)) (leaf 0x1121fb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 23 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(inc h 7 6 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 37 5 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(inc h 43 7 (by decide))⟩,(up h 122 [121, 126, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 40 5 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 33 4 (by decide))⟩,(bitC h 48 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 19 4 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩,⟨⟨(up h 75 [73, 79, 107] (by decide)),(inc h 48 7 (by decide))⟩,(bitC h 60 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x107607262)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xd2d9e33a)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x140850)) (leaf 0x1e23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xb355f2bc)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x11de34270)) (leaf 0x1fe37c6b8cf))) (.fork (.fork (.fork (leaf 0xe615c29843) (leaf 0x12a8a4)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x13625449883) (leaf 0x1478de)) (leaf 0x1fe3dc798b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1de33c5788f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x2b7))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x111e1c268)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0xe05b924c)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0x19226444809) (leaf 0x144e82286)) (leaf 0x1ee3cc71873)))) (.fork (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0xc3d802fe)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x12be50278)) (leaf 0x1d239c638a7))) (.fork (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xfbdf025c)) (leaf 0x19a32c6288d)) (.fork (.fork (leaf 0x17627c4d88b) (leaf 0x1626bd296)) (leaf 0x5602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 24 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 0 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 31 3 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 123 [121, 127, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 27 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 42 4 (by decide))⟩,(up h 121 [123, 113, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 35 3 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩,⟨⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩,⟨⟨(up h 77 [79, 69, 93] (by decide)),(inc h 50 7 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1026230880a880b15b444f85728807218c11043fb900a03cc1e843f982be127a1fbc74f0eae202412c82d287eb05640c2821687e712d444a84b687e31914323881887df176c40543ed8ffe127c44a849c87d71d5c16b886f05a50fa60e3821687cf29b40898a6e87cb18e4454863685af1d3c3ab82d71011089e0d3822687b7170c3d186e487a704cc402437b86f6201a1e8c12f10090f3e153885105510f0e0ca8212878313ec40643bf8bee16dc30f42d784a20b5a1dec2170712172c31f404980920f3c40343b98ffe0e4c26384a6876f200c3e28524876b0874278843f08710ece06582a08763135426d8378875f117c25a43ad840e080c10a43ab8a860e221d4c5810b0620621d3c63b114e18fa1c5c6d90db6084a1c4c6490c86085a1c3c3930c92188a1c2c25306310e0e132838186820c3a1bcc69706f10dfe119822106fb070c0e2820486f70d9c33f83798d36085a1bbc4b906ea202c13282f505b50dd625f889109710dce3da87a706290dc61a1830e86df195432c821286db0c3c1b5c1c1037e08121b4c25f0dae20221b3c8070cf6071c33f41b3836606bc102436398f23222149c29315a90d861498ad286bf0a4c568435d85262b3a1adc293159902e605c89e486b302e44f14357817227821aac0b913bd0d4605c89dc84eb09d44eb434f84ea27521a5c27513a50d1613a89d0867709d44e7427b84f626ea19bc27b13710cbe13d89b6864f09ec4da432584f626ca18ec2b912b50c1e15c8958860b0ae44ab430385722552180c0b512710a5e14b892885ff0a5c49342998532246a15dc29912310a0648582bb050223f2176c2bb11f1033e3fc80ce85bb1984123821e859f12fc43f84bc859b06ec10242cb88b212f2164c4c3088a129214dc4290856206214acaed0bb62bba149cac900022b2a142c9bd089a26fa02ac3e500aa200a13dc9af043a26c213ac9cb139a0336232846710060334405426393ce27a4130c4850ffd02e64ec824913b5025604a89848017002c4ca898504c2002c14682b9132a02e44a5895b12da002c4cb897512fd09864af883712c102e64c28941105a250a005c2c901720ae44ae828d129e0a6c49f8297125e09d4131827b050a0a4c130800b190e321445f400b80162332130c26111b50a4e14988e4850b0a14479427b84f6240a131c263122509d614a892081730ae414680b5052e0a644b8897312c2256c4a5894d128624ec494891b05960a0413a88fb11fa23dc47580b911d10b2e485840d120d0b264ba898285770aec473821911d10aee13a88ea8573254411d8952851b02d414d893c816b0ae415d828d050209d4486890f120e23ec47e88f711d602d447442bb8532247215cc29712550a6e14d8299052a247a14dc29712590a6648a8003122d0a5e491821b12490a56131828d1221098e13d8263120109ee142827b11e10a16149828511c50a4e1498295190a320c45e42958016232a149c26111b10a36131828111fd098e13d826311dd09ee142827b11c10a16142828d1906320445d428d80162322142c26111ad0a06131827511d9098e13d826311bd09ee13d8281190231fc45c42818016231a13dc26111a909d613188dd04ea09ec63e8c7b116909ee00588c284eb0984468426384c609d463f8c7d116d09d600588c484c7234c130c7f9119d002e3fa88c08013002443b800a84af002443a800a849f0024439800a849b0024438800a84970024433800a800f0024425800a800b00144148006849300144138006847700144128006800700144118006800300044108002843b000440f80028437000440e80028433000440d8002842f1fec3fb8814842b1fe43fa881284271fdc3fd8810840b1fd43fc880e8403002c3f8800883fb002c3f7800883f7002c3f6800883f3002c3f5800883ef1f4400541f18ed6002a0f7c769001507b6363800a83d317cc00341e18be2001a0efc5ef000d07762f68006838f17ac003419d8bd2001a0cdc5e7000d06662f28006832f178c00341958b5a000a0c9c5ab000506462d38002831f168c005418d88f6001a0c5c479000d062623b8006830f11d4003418588e6001a0c1c471000d05de237800682eb11b4003417388d6001a0b7c469000d059621b800282c710d4001415f8866000a0aec3f9000d056e1fb800682b30fd4003415587e6001a0a7c3f1000d04b61f78006824f0fb4003412387d6001a090c3e9000d047e1f38006823b0f0c001411b8782000a087c3bd000504361dc8006820b0edc0034101876a001a06cc3b3000d03561d8800681a70ebc00340c78756001a062c3a7000d030e1c58002817b0e2400140bb870e000a05cc385000502d61c180028167001c1c080048163001c1bf8004815f001c1be8004815b001c1bd80048157001c1bc80048123001c1bb8004811f000c1ba8000811b000c1b980008103000c1b8800080e3000c1b7800080bb000c1b6800080b7000c1b5800080b300241b4800a80af0d84004404b86b60022022c359001101061ab8008807b0d3c004403b8606002201cc183000900de0b28000806b0574004403381aa0012018c05b0009009e01b8004804b00d4002401d8062001200dc01d000100660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x1b22148c291101102de10e80b68397072c40341d183a2201a0e7c1cf100d11f6124847c8873086c01f409381261ff2045c08b0ff9007e10c801e85470a8c40542ab8556202a154c2a910150a9e153880a81af092406b4161843a10e2084c1091005042e0858802800f001c0b046e38dd22022251c4a30ffd127624e87fe894b12943ff449f893e1ffa370c6eb10111b7e12b87e28dbb1e4c40646d78f2e2032363c78f101915c62b888048a17142c40046bf8dc6202235ec79510191a863c8880c86230c444064573826a201209bc137100904ce09988048adb086c1e244f38ae620121cac56d10090d960048364865f087427980f308721174401430590121d3c2e385a685330e543ff4063865e018c4d189a5133626644ba87fd013226144c489790532257c037896080c70c144c286a10ffa25d44bc829912be018c4b04547971e151c5c8407380ea01cc10246bb846e088a359ca1b099628721edc3db10111ac612e82048d5f00241b2438d843217e41d0838c8597130c165417386ea05cc26382168d4f1a9c35788188ce319c44844305860a2632191c32318991a8e1918c4a8d430c144c746458c8a24d2305c60b128919ee40385c30d7219ea34fc801079a1a7640085370a1d1a0e40382370b861a0a348ca6d0a7629ba347cb8f0d3a2e42345c3a30eb612d2344c593072e12fa343caaf029a2ab233cca7b14fa29b45378a6110922962325cb3f0c962d0233bc6a91031149629288028ce7087c419822885eb1d8417a880a8bdf05fc155459d81960aa22cbc37d063114a617982d088030f3435c83b7871217bc10b4381834e0892183c6990d2a2062180c38110190ae640183e3076d05362cb8805029a167440142a581fa03ec102428d87c6105213dc463096909d6152880a81730bf42e740b584320e3204ac4430a1501fe401845b0a6a14a2005c6730cee02e413a8297139209ec1838301001602d414682b9135626644d6895f12ea02544af8999126201fc3fe40959272253404a8961133610044a1409592b625244ac896f12fe02544c84301860225a44ba897c860f25d4183897f1326002c4d6467784c627ca339c9f514090cde13189f0852f0cdc339830513260a5c18389808ce726a4182898d130a269c4cd883913310c1614b897512f90a661408964852f0a04180896a85030c143398677052e0a6433882808cef191449b46738c16251a338c905074a241a330cabb000e2af2329cafb000a2bf2328cbbd0d8a2efa215c42b1012307c3a88c1c885730741728c1e86470c8c62485c7188d0c8e404842b18920c8c623442b88562032323cc6904ae31aa18ecc71001231ca183c30112de0c74305828d12950c0618386470c8a0c02323c60b129119164988801126601243fe429595de0a54405818115d918ce40087a50c53112c28546159006118c2c7852c8c17250402a89428c072ce45a68b4f167e2d04599885b165517ee0bc81668be7116425d45f1901206740cb86e28bdf16f431345ed8c42189c1c98197042d17ae35b86b5103117a61918771062d179e29b8535071105ae000816b02cd148e28888008583300c1608c04820f033402a8523020d179640183d7082e056429545e390021e9c28645e1897205cc08682168bbf049c0ad84168a8b15242a283f08a9b19e440345098a1220020b9c4b502e612e22a4c5490a9a0e222eec59b08ba12d22edcb8f172212cc35888068bb320343c788ab0f2d0b360db82cc8ba30bc416d43238646171c4044313862620322e7c17f0541128625087fe8b8f1ecc400412f900a03bc0718149025d0ace15982b5042901a60328069040916ce138826f040916b63288653042d048620c8121082916ae33d88068b530c8412c83188b4f1b9440445a598061cc460245a386f207d42d0c6ad0d66085a2ccc2ab10760a922c5c36905a5161e536811914dd160626e84db103115de627834d18a110ae6238c4908561ea4403456f897a21ec25d4559900a164427d856e8a8f1a8c35082168a87288451b402180421ff22a0c3d70a55145e40584610a2d14fe40284810ae514f613282f105a114be34188068a431d8c27f451d8bae1d7c1f2446584a6119228dc2650a330bcc168413182622012161c2c3102d145e40587c3071610d639088a70e490fe621a87fe82c7058c1fc4505890e140e220843889ff0b4443582d488a70bc422944f99862093461944d9908a04c226ac259062d12ce5c78209172112c66018c050e761cf410b44a9842e16f4341449584a62022249c1ab062512463c9889f0f311216111885f043d11ee5b18b7688f32f241258bca88db314c23644778372087a23ac265061d11ce430831488e314bc401446f84b20c42127c24f18b911b61278c5a839b0734403446b88fe117c1da44698f7a1edc40c44678b36164c2d083fb100511961908316887b1c8c405417182e210f2229c25105a1113e3ea87bd0b321fa221ec5c71011060e3ff84a10306127a219c4330ffd10de405871f11661c8a1f4c15507d110d60c4818509390fa61f48216881b103440144338316061c24e43e987d2077c30e41cd839a21340e743e982aa0fa2218c4c509922062217cc03056e3012215cc4706523122214c76705a1106e320887f0c7d104630f88a90c39093e62b824f18b1103e2818501042510363e184630a49)) (q (ReplayFast.packedGroup 6 0x16aa40dc3df0ad9205606e82d090270c1416f831b102d2046402813b028604ca407c0dd05f60b42182c8090b86112c18247b5900a04ec0a0857286531ed419488068ff7142c0a785228fa3202439687d08ff320243ff844b0ea61b8a3d7c7af10051fde40387b10cf51fd62bd853e8fe70c3c1a188028fe3019c03582048fdf0bd416a47ed85ea0bec31b47eb820212723f4c213091a02d23f3c8030a5a14ac22b83d707111f9622d852c8aeb15ec24085748fc7038c07282cc8153170435f40a78152029c40b448d891a122c10947e1891e0b4a2dac5b50b9216ba3efc24700c208aa3adc75b099212e221ac4351015178631b863b033217823eec489090e084a3edc3910169140e24385028fb30bd417d87d7842e0e242e686408fa3202437086e30b7e112410b41dd8dc607742d347cf8bce0e24224850c8f9b1b3436782128f9716e42d747bd900e0f34287815d0cfd1eee06e87ff0af6098427947b385c61eb23d7c3d70a6e11c623888930a551cb6396872f042d008e03580228f5b0b4c42082da8d63096c35847ab82d2059a3d4c17d02cd1196232880c8f4303e407b82048f3b05b40b345c780ee091c11545998b32202a194c5c7065220222c5c6cb0b160b8c40440238046037c00f479987fa15b211ec23d0d72201a3cbc6d30daa084a3cac4e510011e4e36987918ba616ba384cb9b173a12cc5c18b6516dd1c1640284810af615c22e8c2e304a21742064c80b068e0324150470197ca2fda1aecbd9176a0d7237fcb9317491bde5b58b848da32dac5bf4687968a2d6a338cb1b165d198658d8b348ca71984329464794e62a222c1ca73151d145e5238a5c8a0b291c531426384c628da27cc9fb14210d6e4fd8a0a868b0bfc3848b4685ff0a543438b30852b0a5417f834506b62b7a14ac29516390bfe27c82ff0e0a2a8227cc42b0e022a2a215c3510dfe29d21a8c33b0dee297a19dc33b0da2292219dc2630ce228e2131c06506a2288a032c06506762832032c32504c627f201fc21b00ca010c078803e86a7020402e8516865b087436a85010a09095e2c182570d6e1d543d787e285770d4c19642818502262415d864713410c96140832509f2262a191c42b0645194632883228e2710ac389478f8ca21c4a3bbcc0118211db65ff8c108ed73004607476997fe303a3b1cbdf17e11d665ef8bee8e9b2eb41b04749971a2e823a3cb8b17411d065c68b9e8e7f2e2c5cf473996c62de239acb3b16a11cce59e8b508e4f2cf45a9472586ae2c9a149ca9505251c8e54b82928e4329ac53f471f94d229fa38eca6b15010d6651f8a528017002c517428186b20a044b3435992c625ea18ecc6106390d3e62f831c866f318463242ed98be3192031c0631429002e031800b14310a5e17689fe80c71c7419b8359069e018c14b89c68e3b0bb4501471585da280218ecc630639093e62a824e86473114191471398860c8a351cc410d451c3661f86a28857306c2154651983210aa322cc170c89182e60a860a86c32eec1b0435f97720d7a23ccbb708f219445e1447988f22f3a384cb2d0d0f0a5458c435795d20d5a1aacae506a90d2e570834a8ca72b741a2429586b61a1c3298adb052a2bc2329c65315fd1a1e5848b0c85272aa41494327954e0c9a181caa30605198654f82fe86b71c141ad8661153a1a1c55846618cc22afa382ca870e0329c437fca5b0def2914368ca350ce3287c1a8ca090677098c4fc4325933e0aea131c64704c60d4419d89c1133a0c92131c26313d5191e4c384f992c625da135c8f704d50d8e47a826a863b0d8c18e864718dd0c7618e8c7686c70d8c27c864718d913e618e8c74885713e4617842b184913e627c8c388c8b1914616842b1845191627c8c368c17182c615842b1841182e27c8c3486c30d843288bc686c311e45e9435f86be19445e2435f88f22f421aec35d0ca22f021aec47917990d5e1ab835d052a2be21aec653160d0d5e5848b1486ab0d541ab829515ed0d5e3298b0486ab2c24589434b86960d5414a8af486ab194c581434b96122c421a2c34506960a54579434b8ca62c021a2cb09161d0a4e14983450d0e2ae21a2c661158d0c9e1b083270d0e2ada193c66115890c0e1af83030d0e2ad2181c66115850bfe1ae82ff0d0e2aca17fc66115810bb6176835700c627141a542ed84c627ba15dc2bb06aa0d1419389c28577098c4f6426b8606182c32282ff05760bb4338425f84d6202c12f86d110111bc661382f518511bbe36a844309e205821b6c80d067e0db233bcb8f1722176c33b468384621a0a1e4c231100e1e8c34143c584360f241e245f3898617ca2f7c80b067e17ba375c6c5044917ee00085fa89ab203419084d48a07087428145138436014401f444f8d8a11da004c009089d0b2616487fe87070e0c4064135900a04c441f81348a23200428988810a211b6e2cf80090eca1b0c3f4416382c61ffa235c6db08d510162028804862b0c54406430f861e203218bc31710190a86150880a8a5b14b4401450f8a1e2002286c50d100114ae29588028a4f149c40144a7894e1ffa0e4c1c9100d16be00085ae849b09343b646e78dce2022374c727101517d600285f48dcb1c7440546c98e4a202a2b5c56b10091a0634088068cfb19f440340cf819a033a0b3c00102cd19fe33f88068777000c1dd424b8496) (q (ReplayFast.packedGroup 6 0x127a014c80307ae20a2010c0210052007a1f6c8010a6a112429142e58ea205ea0c2c7ff0e9e112c1f6417b85ca2022022c16d008902ee28581850a1d01160bd81668077011401d880500da088411888070f4e2002052c5d5042500ee402806d00760fe443b87b50ffe23fc339822110ea1b14123823f048a08cc1188235100e0e8c11e80bb0c4a130c45d80cd08b205bc0ba817710160d1c052813104c2178417a82db05420aa43ab8181109e128c35f860d083519ee15983ce8a33067437244258662108e18d831887f320140368045044208c440383f90f4e20021fcc8050fb201121b4c4250846206205dc12d117d00ee47f8b2b008a20140368ba311ee03cc42280ef01e230ec400867304421b14123823f048a08cc1188985100e08f43d387ff10ea00ec06e826101ca23441d188f10bc2189417a875f1176202c06688d28077290451988010ffe0a144fa829700c609ac4af828109f228ac51e8a4f00160d6411e88070f4e19ec45e864b11822d9458b85770de2304c5ea8b57150a201416882d307a60bd401d82e5027e02144468a9b0f7a25d44cc8587076e019439088cd014a237c22288c7144e0a4c52c83f902ea063405d850b105e28ec3928a65180a10dc1e5880b17e6292c39a8a7b0bae215c1c583690a32202a42bca6108f62a445bd8a77064e2a341aa830316460d2c59b8b1f169a2ccc5b08b4916be240442b48d3868e234a480c8b917c523de02288f7100a01b41108231100e1e9c400487580da19cc43a822091ff090c33948fd91e20e22430c38910c2085a47dc4c308ae0b3a312c3890c4923e65af885796ea2e1c42b48f591ea200a47bc0450fb22012461c6cb0db91f66400880300da19cc11086c5048608c4403823d0ffe239443a88c3100620bc40a880b11ea1f62461c3a311ee0e2410b88c3083523de22b88ba91eb1f0c3f2487584661b1443a44018802189a467c649119d19ee40388090e9e112c2e1867b07b6187c1e583910f2d23ce1a0831885931ffc2618445059221e425348f1825a056444448ef85be205a43bc805028e21da0acc12302b2105a15ac80b068e0ad2476c4c3042d23ae26284b891d32ff43bb885311cf302c606842f17e62fe246dc0cd069a1c5c40582b58302236a096c12d023e105a060c80b01820ad41e748e5900214dc1e6888891c72dbc5c18b969113200428688890a1d150640183890bce1502140c97505010d8e45b880084d70d8c14c826a91c32c7c5994047900e011c10381cc84232e3c1088b9091bf20043ff813f014a11140c484a491bb2f9c5fc48db909e09d246cc2ed069d12f613d84630979235e5218a4a8563033438d8181056116865c785a11721053e0ae814f0cfd235629581750a49055629781550b55234e0be82a0866b16dc2d742b190160cd4158827491a303bc0788204914b18ec452863c919f0e4c3ab8838918f200440283d3027e022405287ff02ea06140c488bb0a160b3c1d283a1079611fc00f88c7042512de21484b6919b200429a80a49197202c5fa842f0ed22fec605885291932b5c0b88ad8918f000410248c1976208f45d948bd95ae171456c484f8562213a45cc5c30dd9229e536854b14dd223609e813b102d10ee21d816090e71f141f182b902ea14aa022c80500da0114121821e808b2014439804500da19cc11086c510e912f606384bc90bf1b141cc83a690af1d24384874d17521d641af88568a6714cc4464045900a01b40228243043d0116402806d008a08cc110404590022034022830f0686200c19f880b0f920c44402806d06521f9442f87ff0fca200c118823d100e22e4231852d0a6e189242fc2250d8a1ebc3af87d68ecf16f431381df0a5d189610b83b70b7a100643c8624808b2034402806d01e620044018045117a19cc1108231047a10041948317067e229c405875f118d1006403880111821d9c3af842905b6202c07287ff054a1d5c3d4840110bd231e40188c50bce1f9a45cc8030bce0e2445c852a918b1b141d1863a918716f40cd852e91831b1412383a30c760e241e688bf8bbe19fa45ec80d01e6200c22b83a30ffe22ee26184bf096e09842144045900a01b402286c5043d22e640383cd024e19fa022c805101a2004079806d01ba204416882d30ce6088441782f505f20bac022823f0462202c40b880706621ebc18b87d706520c6c40487510b86112439786be8fcb200c29a87e4916f112c3ff48b58796084a453c33f0f92202a052c801027e148c22287fe813f266c4cc809f014a085244fc1610425061e0c38522912b085c1bc88918b961a4a446c539103122165c38b9a90ff2e6c5d4487781ba0f4243ac23d0bd9034e17882da818b034c062841690e701b4119822090e305241fd486784620882430c5bf0c45035624f80d50949217e2e285aa90b3222425048578ed22f744298beb10ab2fec60548538f1e1914127870d05da11b41a7484f855e205a426c537042d212e0a88816907f11fc24182129077292c53045ed8c920244055841b073618ec3b382db0ffe1d5c2f648398c4222843114837879615b2417c2f3102920b61d1851c905314dc29548278722084a412c5cb042d208e36083e307461052410c5a7030e1b8240fc80308ae14d429644a9831a05dc29640d98c3e0364313437b900e0dec1bc83cd0951207640385c30f62) (ReplayFast.packedGroup 6 0xbf640087a709ca222205cc80b01720bf40bf8869054525b65b98c0b170e2fec4b5cb9b1276249226cc80509b20f4a438c871100925a61d1884892cf05340a3852a92cb11e44b1cb9717321a3c5bd86d092bb1ffc2618447094921262cd827a8e4301b4464471d8e421c745368a6f14ca29644248a56917b20243d285a6902720043d287fa8f9f01b4037856a8eb306dc48643f98ffe086400f821305320fe2020c0411025194e3e788008b8b194c2e2436186c217121a5c3610eb10c0e181834a8ec7018c51545c58b8a1d8a1abc5c517d90d561aa88bd06ae2ca24adc35516490d7e1aa8b2280f72eac1af407980f201ea3e5c4b3100e168426984d10ced16163ff858510011ef604687ca835f1ef44004045835e011249ec2df127904fe09f8363094922862fb88a0921304fc1b1849e9187230c40648c592122032439c8731005217e12188c48ff3090c42f47f585c61fe23f9c7f510091e4e276880d09de137c3f946638cc61e4a3ccc4eb07961e624acc25502fa1e722cec80b06821672195c0a306550b0e1c882c2858b0b1c16245fb84b606a40b685fa826f04dc402467f8cfe201a4abc0f100f206ec289416b84aa06dc0be816a92ab13a421f848702c10f5627583d5078e1e6227cc28509f1254e0a685910265149e293880292a30524401494f8f4e1af24a6c7c50d79252e13382690409252627686a080970b4c168804b05ce205a4a3c5b302cd251621f850a92871e5c36e4941901a195c3e088c2927f0b8c169493d90121ffc225875307b524ee5d4835e92730e8c25a4937805e007a49ac45d126101ee03d82049267195c40649318886058225dc4c709751146228843a925f03cc479406f80de1ff2496c6530eb124ae2d2880a92272e5c23cc913174e11e20f2c1e516f523b626388ec9253062c10b491b970e21fe43f835e90b710bc258880a8dff2cfc42d8b4086bb1bfc1ae4315901a0c44432831486530e8c31d40a38652200204ec84f013a028c15948519006295c348858794c229da1f3c80b05e60a9c428882a81331ff44ba80988553161c1f3881680730a8401c82a891df202422385a68d8f0b84477467994fa19e452b8a608b5306ac1a185a8826f04dc41883d081eb03cc07a86c68e77099c3d4438d840a01a400f42c389060e32160cc03180a0b04161444d94da152c5374439889a1ffa027c04f08710b1615b82c51016085439d891a924f2e6c6058ba917f60d7c492c5c517d5248e40582f3054120ae40582f305510af615e8731101507462bd850a8397201c0e8882b039524862c885248dc31b84404404980921ff2445c74300060852370c6e711161b8248fc003041a085248ec7a70a15246e001821692331e943cd49178ff61d0a3a8c80904261e5c3a84915922a2012475c8eb100124562c7870491d713b43194627846206d411040d98c4e03640ef821689cf139c07a88028b1b163447548f9901a03cc1b848e9834e01b4121875691bf0334231827491970e8c20c446f8b2615d2192c80d064211ba04cc281064a02644c248c18366219a3edc3ff09120e7c3ed48538ebe0ebc05283e48f971e5c3e546f190a61bc4474485390121bc45fe877711be214a45fc6f1117e23045a78b61169223e23a6c6f111951c5637888528ca31bc43284653917e1d321aec8c1117e0d72305c6f10c1511e645f8478850b0a1438a4295917a194a135c285117a09ac14a8b34869722f41a54355917a0d52392c8bd0e490a5e142829680c70a1403142ff850a22f413582fe86a30a141358350868b09ac14288bd068a2d6a215c26b050a10ac5444263850a09ac1314325850a09ac1924281850a09ac140433b850a09ac19d8a6286b3002c1ac478f8de21e3a191c6f106451c4e37887128c8b1bc4322476391821d8a3acc8c10eb10d7e45f835e86c322fc5d78360922723045ed45c591822f720b8c5c502e2201a0f9c205059a05f40f94911900e084c48585b70b55243e07180e50409153e33c8a411495152e2a7854b042d2436121821e8ec3202c10b872d0b9a10f21f7c76105a106060c083ee9143175419a467f8cfa228433f490b8cba197c10949098f86230e3d188c2920f1ffc253888b0941241617d80df05a1240e1d1875f0c6d042e0a6859b0215012602488009203203427d87c50d8d0e0611883808a5b200c3e184630a59238e4038231039915a64038b670966238a2acc80509f620142ac8591112e15a247bc593097d239e40280dd028e04da46fcc0b181a16945fa8bf89177300c3a18c0480bf20140a4805f0ae50196135828500ca1acc2a1486f85a621bc16a4395900a0e542b883ff081d089e118822691331bc45fe88e70eee1c4c322824f0e1a11b445d45278a4e226429248d38bee17e410944e789ce200215fc731057e202a464c2330807100c11148c78af6200243ac5bb0b4d002e14289f510ea002a460cbd504be2f5a142c7ff050a200245ec8bd1192201a45fc8c10ff922ee633831c90eb0a5c031405790160a8413a8057109d215e405817f10530bc415047d9827e0d8c285474580da219a05cc0b910151196406833f08c91d0e3a28743042d1d9e40088030a6e1d9c444469d9002200c29b869d0ecf047c2954099933602644cc45198a321b223abc23104551d462dc85a68dcb1d9c4034459818e040420b43f9887e)))) (q (q (ReplayFast.packedGroup 6 0xd8448986f0942b2a444d24a13944a25fa508cb49137d09264cd8999013e1ab41248426941b0a6c3964a0b86b6150a504c1b911fd013e039804e93db2d3439f8847125a2dcc3b48b8713d928162a18a4c9407164c49c4a018a86145a4ffc24700ee087a46cc8d90c1627f6351846c93f72c8459949f98a2e06b24f9cb8313e32d244df8b6e93771e8c4dd435d970e21fc1ae430396f6299446b8a91134a0d7c5308a770e662cdc5468b4d0606211c58f873913df2ccc45f49ed924e1c524f5ca8d060527a62a18a4d14c105e60bc816693cf1da4492885590aa1c524f2c58f11f5278e2e187a302a9278603088c8888f130c22384a2837f06fc39d4979873612e2498cb711706258c4bc8b968a93118449840b592e2084c1cf80b4830711142bd8183094a0e440c484eb0a210eae2a483aa93bf0f2c1b349dd84260f7e1ef87988d0f19c434349db8336065c29749d990020f340a7888893af1384271821293ab1a6c33f45c18b821bb24d4c23f1351252640687a712911b96372821693a7121433f49d1901a06c4192462990021ec4314411794da045c537403587a200d40984951900a139c272895107a1273e0d78216939706bc4e549cd829201dc1e849cb86ce085a3efc1b904661f7a0b0c45d02c105ce1658217072e05ca4e4c07706890dc60dc8370938f1ffc2618445094d27160a6813690e301dc4384435912610d204ac7b101291e46406833f0f520a9418745bb8b761e424e1c117042908365c7820d172110d605680b1086927060aa8388923f2e3c5c88211123e16824ddc5c30b5518f60ce863c886b202c39686e9086a173422d8216921b0b3410f487d837a24322a2c367029e085a27ac545042d13c627884f512210cce19984228c830e8c2ee463d8c7a21f4320499f82860f4a4bcc4b316c91c36386846c92530c6c18f88168e9b06e447f453b8a76267a378c53b06ae1bc43a6892886bb14ec4bc835c852725e429d829292bf14ec37848998a76226245fc9790a7622fa032c9bb12be01923b1c53b0e991c5629d87148d0f25e4343426b9376257c3b1826a8e7325e439c447b92f211ea1a8c95f13760d42215c95f137610aa131c95f1376098a140c95f0501150e4dd8542867726ec4af833a86b326ec1ac400b9376002c51f8a54849f14ec127446d8a7611b24dfc97916bd26f64dd8a3c92ff26ec51d484792f22d822a2c5cd0fae21f431e43f1901a0c6c1988316875715141d583f08623203418b884706210fd61b383f4906b088441a8228909b14d44264345848e11da17fc9bb12f2257c17f86870aee0d1215ec2bd04761d0a37fc4eb0fe5007600e81a28cf30d1c4bf4583888622f225ac58306050a3e06684b483930a2c14781c88aef1bfc595453b8aee14ec4058c4f0f9231422bbc577100514ee627834918a106365338678830f06340c341178a76045c40143f58a160fd428749bb9462139c519454f90062964532854e937301b41198220936f20340dc834310d926d6362867290db2034436830e8c8f24945fd41ad8c8e0a5201fc051035a00fa289c20500d20dac28949b394da0454537498f85ca0b524b0c2590f65026604c895f92be01bc4b04973949a29844c744e789ce25cc40244938686124a4d8c35f166d0c961908259064a211c18b49af80c20892436c86d062513ae27484eb042526b64038223043e1ae40de852e9357036c06f837c848309044d4c22d0445269e1818a7715190c9e23c8be686071d8c18142938ec61c74533829314f61c945488735064e11ec1af873f166e24b45a6876916c225b438a42958ec60a524d2c763064d1c8e3b1872293471d8c14942ff8ec60bfa1a2c7630689268640387a70b55267e5f9880b06ae2fec378877717ce1c545f185a518152676402814707a101d603a802d003d00ce405817f0bde00cc150499788ba1bba4cac80d0f4e195c36e499385f613fa4c8c68f16f5235e53d86790d22235a204c343067e102440148e78422168400182b290ef203427d87d50f7e1af215fc389076e0e4c41c42bd857a0afc10a44bb873612ea2a5c54b100120c640288e7106221da453c8a71001193e59f864f1681263e53c8a410a2d24a65f08be691170afc445482381aa24a425247018b36208a1aec76317e6202c2828a77151a0c0c58f8b3316922d7c5b78b83172e11e41ab8bfb0eee145c32382950ce21a1c368835d17d22fe460686450646093c46c846d0d46182c6038c090b4a2f8c38042c59806301439e82c4931b233440145ed8bda18924c5c4a710f321e42524439887220024c4c801079613d428545798af215fc40c49878736131c25c45f190120de410b87430b8217c42fa488b857a222a4c1c3df082921261ce8848905320a4405498180ba020423f844108ba25da4bfc80b0196248a4bec4f109ea084a2d6cb3f0b5a2d0223ec4450a6a130c23e497b88c205823b1ca9b0b0a2a62031c76300c6210c507406380c628a2421ca1b143a210c503497996ae06f45aa42c598060b1460249778f2e227a457c1b110cd228e404844b0b8610b635f88af0b4d02a640487b10a6e14d439680a9042d109e213842d042d13be1158235045a205a23ac4df09da13bc401880d068206c423a43b390160d041d940d384ca034a373c8090dce228c371497389de20024b8c3fd07fe084a4b7c0dd0271) (q (ReplayFast.packedGroup 6 0x129a11bc2370ff9267635987fe8f2b1fc411881a7044118de273899d0f2a200a298c5d70d8218da1ebc7c307ae14c2534c8010f4a1432531c06f00da1012483c393120d291e523880894bf1f744de497b871625ea52ec44513b105e60db81788d6f11ec39f457f8afe1ada52dc7f1044129561e58628894b15ec22584a49097050c4254a458fba0352477c3cd13b1130647684c0806f23b4250402f8ffa00bc4778a55148a00dc4c9825d01be0b3216bc099126100de40688090f460b5c400402f91de295401b880b04a209a440485c3005d295647782fb120a0b4406d82cc94a7131c25148ef8ffa23fa1bdc7a706f503662e187a3095203641c8879711dd129e2bc84a681db1a64076418383062002524c2e505b50cce19986c6948f1ec416b4a45837223fc3fe4a27911a04e24a7c801088a12940c48510929b111451348a39012221e3a7844b07b50b5e404874f114500be17d87f111fe232420181bb059a08dc125802f003e0b5c14c8410883b203427687a71125105e20e8887082d1106404874f08821b541ed482b901a13ec4a6479f9016032c41546b78d6e1e7a076c69506f20e4c0764945901a13b44a7479f8fa61e7c36f47618a22129406a876089d313a44a24a3f85ca0b6a340c37b06f21a0251ec27f055527761b789dc89af137c2c884f28497037c125411189ae0c1a05fc0bf022100ce405833f00651606609864481db160425040d781da035a506c33d102d1cae394872b1419161e525858713d524c627c86b314250a362c8828c88ab1d4c16d443b88aa10ea26ec26105a10c7617d890504960b4203dcb7b12621c2423c807b0639092e06d8204821b090c115410189ba1604080810d060e092a4dec4ed0af615aa459c1bd11fd1fe632487f88a0b2904525850510011b6636c88a091271af445986a08ad715ac44385708f8f29dc3e4443d8dd2224c21e409f90061f1c04f49a386be26f225ecb3716f612f2238c47110051a1e116823f044919b652583028ccf2d3439c463d8cda199c5b28b91134914b60d68691100112f658b864b163e2d3439c863c86072cac52b8803162e0c0a254c5c30c3d1036595864b0d0d0d76595864b0e6a2cdc5a687390e7e24b41ae41239006202c3e18463081a14b425e81230951214652588508d932f8c404874117121b22269c37909a60c1a3b1c68507c91b2649687628a33091c030822489531b2428c84a9042d25ae52b89a3100515f63e9857d0ae11d8e4b5876286d70d0c1b58318924f1da45b787151712249a191c92517062fec5cb8322849b04041264a3b81461e9c188435d92a20d7251cc1eb08ed28de1ee8414905b1b0441645e38092178a4eac3cd13a928d62ef812d0cfd28ce0aa80d90a5d28c61c487d707320e9a517cb9700f528b64ad8b3683db07b420a4a2b8312085a44fc48d113d270e23d89511385289e26f884d0a211416282846c93c712344f18212942f03dc1c149f981f20e0a4f1c3a10b1e09ea4ecc4df109a14523b0c18906f10d3e2318518849f093c1a74435901610d43b0499b900a137c2c784f2903301e422744cf90a227aa213c99b084e2662266c4cd099e20624dfc28106b526f659b8835969a2542117c1b1045e20d24d6c1b9135926ee1be8300934b2cdc5a687390e7e2692053c99b014e26624d6c33f061d193e508884f0c9e19c422681ac934b2ccc4a88a11170e285a378c4790de1268e4008a410d2227e24c0cb891735092e2f5824a910319843258a108d0322043404723848611da27ec08f09fa26021aac72306a9211e4d183548e4b1c8c39242ed93461c92127c24f05d91ce6423873892ff211c5ba4951908e2dca031c06313791f2654989a4869b289c4bf43498692202c3e4834d1005226e24289ac86ef0b941bb451391a2144a278c89b09e11f6e4ec88068f7b26ec40346cf89da2542223c4470ffd19564f188068b7719542dd46798cf2202a192c3251019140e1038347034e090c026817f03fd138603887bc88a31b3c270425588fe1142022c25500890f3e1e7880a89ef17e43ed446189ee1b3c230850292b306a44ac4931926215a214ac9bf05291fde11887f6813f1184490400593362664002809e945306c411882209243200c1f18920812b02544004a2587c220da215c42b0529288e54189ea944306e44d744b594ee12d243fcb8910fd11b6236897292db1da45a68715108e25b24f3c5330a21273e1908314836708c40d9822093871cfc5c3892d173624ec5f9880b10122f842d289e690ab1da442a45438a8614124dfca4108550c764928be717f62fe46058c070c8a0c7246cc8030f8e0f8c2cd84630a4d213e5a589be8c770e2431d46a3924a1d8a0a2c145109d11b64e18a76866f20041b384f10176273a191c47918162f9c3228bf90646301c12788d8863b0c8c305824f0d460cdc236831c943f028c19085aa8f330f743cc43f581460c841fa4a1d8f5e1f9410b4a1b8f4e203250cc88300fd0c0e325830290db20340dc886c93871a4452c4005800a109a0f0c80b0b9a07843744115822a270a4f7c80d01e621b23b0c0b3015a02c43b049af848e26ba2a4c35717f5124e079849289c313842a449038baa240a107cb331421082e5c78b910416083c40b463d9656192c4f741e183c218f2050c0a1013901ce0398344942f2e6c5b7893b1706) (ReplayFast.packedGroup 6 0x206a27dc80309f62482274c06d0ff90ec6274880082230ec408848978e9e1afa3ecc7ff0af606120bac8010af606a20b7c16f02e91cc613082d08cd71cc4373417582ea148a1a7c34f101504160908419020a085a329c0cd07cd058641f81608c9b112c5484117822e06b231ecb33142219345a0421593d629dc08bc117042917be52f88048a9b094416c449d912e1272286c34703e50abe40582e7055e0662254c5df025a1532146c6c105190f3e0aa852f0d56085a1c2c80b05e209942f74283867e0e12085c0dd1325025603687fc80a31ff43a780510d961e9422585c30dda025411b865d046608c4141854d08220e441c9897d0e5a05745344095812a15ec40287fd00da100a04ac0950722061204ac10b00a21d3c36587a50896170c37682830cba242c4be80948507170c3a783cd0cd61cb41c98410821719740de865f0442042c40284ed0af61f74037859309e5067635887b282171c843fe4051938a201402887210ff901464ff898505020a14031800b138a2a1432b8b7b174619740de8b170e9e170c3fe88ff00a22cac273878d09ca25f43258c3b100629641c889f510621044498877714a225cc38e854f18261f244f582ed06be2c7c39a863c80a3170c3a789c5100a202c32e81bd0cbe112c036805102fa099c39d8403046e10441c8890b0f2e1104141883f126a25dc40180cd068e09d2028c9c5100a0144487874f0cba197c22587a50746042c402806d0f4a0f343ec84d911ca200a085c10b0cbe197441f81bd100a01b42e1874f09b204fc48488ed0722242c3cb897708821bb4256867309fe06740cf410b900613f410988d3072212a441c866b0ca501460de89c5100a01b42e1874f13fe202c32e865f08961e9400683cf073e0e442fc841110720e1c375866b0c8620fc223886111ca200c1a388d100a21434478854b02150f3e2e1874f0f4a112c32f87970dda202c4858441056e09440de865d0ce620fc49a83a3076a200c0668347079e09d417a8181033d27fe4e28805037a27fa4e2c1bd0ffa271432f865d0fba13b4405844b0f4a1d3c2e184f707b61bb4485897704a20adc06683cf05ea24d41d18803068e29f40c0819f0ce5271632f84f70f2d07c60f885ea842b1a442268803000626cc10a47e5815a02443ff88ed072612821bac397098e0dd2293ca7f138a149a27ac7af0fca150427a443d887a202a554c0f310a320045208850954f139c2768300954b05342c783d295470b9417a82d8954306dc2364a9f901a1e5c3d286a08c9f1d3c3274a9d80de100c11887fc95370bac17c8816953319241d344c188c6130254bc1bd034e231440348bd8362282a33dc80b04a219ea3a9c6c10835022e33e804901150cd646983348e2b2dbc5c48749125a1da43a987148c9f22f4404464d9422193c3268b3e952b201446888308eaf069c3ab4a9387421472292c0cd01961492548c7ff0fba127a547c58f0a7d2956179826505b1289601787fe941b09a4168497b9356146a3aec3a30ebe0eba004c75d0011252634387fc80131b0c0044365848a0d92198c33114191be6406890b12910326405817f0191019603287fe83eb05fc0fa40af816202bc21346f38df21bcc1f2494f84b2099440587ff148e20023f4c213073a1fa20cfc6c5033e0f92340c06313ea0a5a26dc86b066503b607687fe81b3036440440378bfa16f42ff80368203136c080418383061ffa19dc681100d017602e897a80eb092c03a426384c60cea475c94f0ffd231e46388ea942f295440449bd937a20124fcc659144927564fc880c935b285c40648ad93aa201a2bec9ad101911ce2be8804861f2034239830e8d43203436b88ad0d411246248880c8aff1d542bf456b8ad6201236cc65d0db10f7e32c83de8dd708dc375493192621ffa0fac34703e92a3640582650b39157609081590aa2157428746a390122f8c351491d887e2472449c8090d961e943e845e9869217a241ec24b0a35188e48782d0854f224c406419990160aac41e82a6814319241dd409d89da1e9436b409b813a028404d82b2832f065c0cc8622920305c40e7482b90562032458c80908961e940ee482b905622c44804a8b8f2e2032544c4ed0f4a1b72409c80109da2004225857b1025251e4a3820491d701244754a5588961e9437149ef901a06e44f741df8336077c31c4533900614cc26f84708ea7302c5fd8925127612cc5cd41a994aa20020b4c807035205a40e7417b8ea605ea543c2e505a5282e05187a506211dde50387ff13ea1acc5054705900a13b4382407b96f61c2449d8bf510162f8c4928bfb10121ddc217807a86770cec4f5491d8af62472540cb9908f1142e02488c70a1524662768918923b247440046338c66200245ec44b117918ce276857b0c6529fe40185910a4d185630a880a94fb09d4066889e830f1fec0c3821694cf20043d889890f2d235e525854f14ce235a236c6730ff90cee04c8285141e284c526833b08da200253ac26904ce1fc2539c80b02fa099c33c48738ffe1204164448f891e0b42093c8030b2221ca08fc11f024e19fa395c72d0e560e6420c4a7191a616ea25ecb2b12b612f24d7c1a7135d1a4e52c842a87b31b041ec869294d7097c12c86dc80eb081403a487984a20bcc16c4579962e1032253c7ff08621204253857910f1129e3ff84810862))) (q (ReplayFast.packedGroup 6 0x2f4061864b0f1a1e1c5d188ab0cba200455d805116ca087c5958b1713ea0a5c031800b0ffe252c528871d1482235c392873508f62f8c4048c1316f61b141238245130a25c41408a850ae61ddc50a814d0a0a0d7c47889eb166e178458f8b4d05ea1d7c599895114222e1c3848749069601ec2bc896b0f6a136c16d40b5900a1f7405a419786a214b20bdc3ab111104d6401896b12d215e403d4123826606f4485865f1566234c55e807d129e02f406187ff07221e34455865d026a06f403e8687129e1c8455987ff0f1a22ac2c2813b027a20044e3812301e6200c33988e50d8a10a431d4135826a03cc401867311ca2a9436284290bc104d605a813082472c5c4fa829700c6002c3ff894b14a21c7452088d70e4a20040288be31012292c03e8c1315661e043c4878d1746195c5bd88ab037a2aec2128b65026a0bd41c7880b12062a141e88a15029a0d7c091898704f605242d08a59130a0784140844d0eee0d7209ac80105b205ec49e86c710720cc412286af071205340a58766826706f4485865f11a62af403e894f017a1ffc1c882190f021e3432e813302762004028880901ba1a1c390867307ee1eb440a8403048a1b1c17a819f046e10940c0861f01fa03ec558413381ba1c8405e80c300fa0e444698219026a2a841ff86c50a360fdc3d6881509b204cc3f6880b119e20040a68197143904d615280b502692af616187fe95672acc3fe4abb837a1ff443346a397c61d04496891b0d452ae60dc892e9317262c3ff4ab789021ffa349c75f130e0b2c10b452d8a5a1a4a55ac7fd12062ace0dc88fe956305c44a3490380de1ff4481897108be0ff41ff838b0ffe255440049038bee1b6448188070d8a0e02557c23704492a6e54d86c705b12ab6123838094431ae451087fc89831d7c2c784c093c71d7c4f149af846226ba555c6d90425247648e880092d3037407389689553203432b87c5092127161218380924313a4037840485231ffc47684810af60b2410b83930772128421c82e50521229e5bd8568914320243d886028b9f271440645bb867e173a141c1b90505010e024804313422002215c1ad0856229c49043c382360f0a0cac6cd0b7606544504a3d947a059a3d7c80309be16443d74935901a06e418b48c586920cfc36e454d85e615320b0c213087e0582427c80d09ca01444624017802e003c009880d0b6624d2415c265063119c6508884f0aee19c229ec0e50a790ae6401859b08ba0ae2332c80d0cca20aa54cc7c1151129f605183210921127624e84a28faf0e241d3875f07361f5a53dcbe117ce257a432c865021929de0c085d50cf1013e00a8013009d223e23582c3042512ee4c3888f097529a63ff807100b61d3c1c88a9094cb11741da454b8166152a354cb8f0d522e424a2c80d0cae25124e2c265138906de12381b7043d252e50386b310e9205e52088d68d3715ec3ff443d887a202a1ecc69b07b118861d281a107c90c063d08300871f0b9c1778816855b0bcc4a5817d05590db61c7862084db005c008880d04da0db22c1c583101122de4048a49116e10b248cc6cb12311cce1188a5a8e4f1c9c3998577166d288e52088d692d31d7c4b449ed8d8a06e4339435b81320d6a210c3e30d8210822eec48b0bb92146007801710a126962f483ec92c70d7c39a8b3708f627b22c3c80314b203cc5208a830b0d24c64028a85155227aa428c2a514461e844284875941e284a3b1c971146e084a378ca150f922aa454146c985ea1cc2045c8070a5e1ae404546c385ea0bcc24084b8885b10b4404460390121b3443a446789021ffa13ac79f033209d40668938881b0e8c361876507c90f263f08402845b08b43f08402845b0f2453288050fc2098426c813d02762a144058251046608c41168085162e201c5b2897513321cc440583a313ea02644988a410ffe0bcc3bb850513d62c7c40582ef05ce082c12889cf0c962cac14b8063149e026449888d7142a0d7c59b8b4d12a22ccc5088b6f17122e6c005871d05da1cd423d87410552205c179880b139e304c50382f50d66202c5d1821f1276091c0cf8361130a0ac41a883f3035a119c2068c3b0dee258c37843c994ca27d414b8063001620143f0826109b22904527871d101609444e78b2b182604f409d834713de2a140dc81a7037a30ec5b28a6904662c5c5d182d1105e10a432582ed05ce0bbc04c8735041624c43bb847b11ae141450a89eb06be2c7c3018b33134a25445088b7b16de0e8c36486c10ec60f22534c7e10805299624087fe8fc31f84400493985ea24e23f0c06b00da201453287e10b2601bc27687f30ffd1f862c9880b068e09444068935037205f439d8311050e09fc3f0819904ea0bd4066893894cb01b4402806f00d6202c1288a73126a200427687ff0af6297e40285930a7d24d640687a106e121c6438880488fb299453d446588ae11f2107cb2b0c96083a195c80d0356119215dc2bb0655219603687fc8dd32c5c1af8be11656192c59b873512690a7612f82f5053a1ba221ec72d08790c3e40688f910ca0c3a4ffc371101904161cc8a98815b02b41cc81050c71273e17882d091ab200c2c883e311a927164068341061d270e40084ed0a4526ee4dd880c92e716fc10b4935969a270a490c9b30009184e4e7880c8c23184c308849e92130c84141481b8cca) (q (ReplayFast.packedGroup 6 0x5fc0cc893504ee034a00ec7ff10160d1c05c825110ae0334402859302fe0bc42338243059e130c00e8585004a1ff40378227100e0ffc1fe819900620acc50186350c5618bc1d180030192174447f82db10fa0d7411189a9059a0b8441c86b9010a00ac24b8625080216dc1ca840f113e1dcc51a8053028a025a00ec243100a00943fe806f044e201c1ff83fd101605fc1788251033200c4159801d068e02e42338857019a280c31585930d1618bc3b282cf000603243ff84c3098a174447f887d06ba088c16688390d7215fc01581a5092e189420086a7034616dc0138395081e227c04987730092274a012c7ff100a164c23384050af6200200ec0250039069601587ff0346126c24c81a51071013607985a88063090c405834701720e8c1288857019a0bc401881f5100a119c47b8503100e013411d817f03320b6c13b87ff126a23b426384c30ffa16f42d187e111661aec29787a7100107d6405817f04a20664178895705b6273c13c8179121d00c6121804d101609440bf8347006207fc245880b04a20134121817f068e00c40ff87ff03722034281880703ea196c02480b9074608ec42b80cd100a119c47b87fd11da1f8434b88010f4e274a245c7e3139d0ede4ab890e86db122c4cb434d87120db41db40998132284c1a6884306b51096520842510010d462c983a306a110964d384250d222964500450581461e94189450189be2452269c8eb0ff6085c39685c0894b27d4140446984621ff222ac9f500c9054e0a9805300c2025a1f0c5c317c50a7e401880114821a44336419990160bc40cc41f38e9e22e20dfc8070f6219f2091c7ad105e0b940918804823b1a6426684d2821f1ffc3a7846880ab043c3e68055100a07cc400410f8d96203414f88030682015440281bf04be047408781b90ffe074618b88010146112c0e8429f837e0a7c1ee87cc853f0154402880103e71ffc225857b14d101560df870704be20bc22a880307ba1f3402a82f10e62212202ac1bf08aa200c1ee87cd043225a412f86cb101a0b4414f8455100606fc02a870f094a03ec07e81f307c21b0454987cc83e7057c0f944a58d96097c2be44558d96203412f80f305910c9625287fe86031a9c4764201874e153a0dfc2010d96097c22a81bf100e0804365880d0e221c2c383825f10021ec453f873105b60b4450180df13560c44180828b06491156402880d037223e4168896910050c9645b81710f5106fe3ff825f0d961c2c3888801101a06c453f844b064a282c10087070e620b4422a8a0301be0c042168171037d01de03b8345101913e61ad8a0088d30e4409142018e1e1b2c40681b902be19cc3fe415f8746057a0abca610f8d02e605c880a828b055c0a241fd86920d040cf41fb94e2084a0fcc7d503fa07ec0fc820108d22462140c28114260d3442189be89eb039c507834d129627dc4df4113871e0e9c38e80810225138e1c783a70e3a153c08944db969e2542265cb4f12fd13065a78738893b2d344bf447f92b61c9a22fc95b16710d7e1af8726889b29e43e4442594f227aa204c681149d0f3e3408a5080171a04005406380c6293a1d3c06314a10e3e031800a80cb019428b437180ca293204cc09909f10a1604c828485030a0427c435d85ca0bd416d41258e9e0492156c4810981005600a82ac86a304b42ae4037806e1ffa180c301101905864eb8160815b02ac0564335879e201a047c08f06690d2e37f8804866325c43f4432f8a02247218cc5bb10150b261b8880c856b0bcc49c409d813a2032152c1ab121109ee0dc8a9684eb193c40441e180de25220cfca89101905ee17a8620809f06ec027415f85ea067a0a0c4e313f104d6055854a8267186c30c849e824b112c39685c30f621bb2091c7ff0af61932089ca15108d039e14082848173032c05c40819006295c348847c80bb137c0408487087e0172061c49d0ffd02f601787fe816b060413a407d8916164c3ae407b943213d2003c07d000e01b43fe4007837a001c10f4041884a2a6a003c07b0ffe11fc3c487ff00f602d40de87890ffe01ec03e80070442091411f840902be200402887fd1012253c11a845f065e010205ac3b5100101064058319084a299440187b50082026e1c782da800f1ffc03d81bd0f122acc03e865f0cba1f743fe8801076a1024455857b087e270c028880900da253c4c5821f0d0e08842278245046a299422f8803019a202c2c983a3099612b41f28181056a09d409d81410226026c003407d8ffe1e1c32f865d0bde200203dc90b0ffe197c32e88d3072202d43fe890b0cbe2acc4698abd017a030c03e87ff0722192c59589f5052e018c00587810f1a1e1c5d1865716f622ac0de8721129e1a1c58b81331296294438e812300f61c840798801100619cc47286c50806166c11b881f0bd901ee0f0880114822aec2c2812500a2235c5b289c7150a20245f18725142a109439a835f08f62cdc5a68951170e1d24496821f1012049454287ff1002095c2c28a410d6627d414b894b140e2c5c3258c1316561b141238245130a223436d828112ea1ddc28289eb163e2ccc508813500f605ec40080e70ffe0b241d1859b11f905ee4b4841b03020aba03dca590a2e10ac2bc807b0fae0e9c1e6817a826b304c09a41e18ffe04cc32b8721037a242c32f8ab311a62af403e8687129e) (ReplayFast.packedGroup 6 0x3ee1c48401046e0882075c5af081a1dfc3c5878504ae1c1407483890756111440f85110bc60edc05c40e988021bac20d407385ea0a82027c14900360c8440385b7000e1ff4400830b014617dc0008a21143e0554024804f00c21ffc2008389029e201448781990d9e2634098401b8036200c084880b0506139c04a85f704ca000403980fd01f6200421480e9139201ca074c3a30b36206419485e70fce1dc43ff83f311e2115c1c44073837201cc12386730ff901ce400801b100620142c7807300de03243ff407380360424405828309ce052422783a3100620142c785f704ca1ffc0a784810af6046420185e50a8208dc0ff840080370424405828304ca000455c87a101ee201440080950bee000400d82f50ffe12044de88050eea01cc1d185930ffa27b41a885e08037201440081b90bee042440582650002123c27f82db0ffe053c00d82e50af626f43ba821f00e61b143f283510746085c1c485c90c7d0256084880b04ca000417981a50212202c179826502921ffc19f81b90bee02340f2830b06420c6c40088070ffa139400385b701d2060404787850346037404a887905be09dc1f380eb06ca25bc09b888d0b1e07842ba40e99016248c2cc80e904ee21e20f2c80b037200040f2880b04ca1ffc0dc833f03ea2014240858f0506139c2fb88010a0215ec0a787750f0a1df43c3869d12420e240ff85af080206042e48aaf1246085c42f80e915460e1a0d2c8030b3a0694401880104ca29dc3ff808d06160c8413b88070ffa2954003808f106203742c987850e09069614181a483ff05c42dc85b1052107d6132882e8347202c17982650ffe0c844038801014620140d181f50ffe06e447283890802156403786eb074618fa0fac8030b3a09dc4de826114a9079613288f301f220f20d2c0f91079068e3ff8801088a15ec4e181890902262a0a7c14f0ffd068624089e483331ffc079890f139a20040a7c57b10e505260a481b913721ff20a4c7ff02921ff4402814f119105e60378220829f163c036806f0192200207ec0fd121d052640180010ffa08cc0a4830d01ee296a0a4c7fd04660424401814906121f84110414982120a0c405414581e624bc3da892882732c8433041198efa1e0c2b5410982121b140dc87fd0ce504263af83a30baa0f92064c80509da1fca05bc02f0ffd025e2dc866281271fc4464408980ce2302042ca0709e901e65cd8b87006b20d426d80318aee2cca013c0cd019623b425f40258ffe009401382d3012a1f8c121821e804f007412d825d00f202144ab86b1006a201c4878093005e0224290802b10fa097c40082370432201c3d3846b00620f541e68026806300c44ed83670796023c109408984b6097403c808512ae243c358809309b200943fe8089003e068416a409384b6097403c8402810b096c12e8079080601240158035100e096c12e807910fa009400e8237010a139c42280f11002243c3d383670fb6024c04387fc81270f4c017803105ea0b52042c085028e053411b8049005600d4403825b04ba01e443e8243003a1ff404380930fc6087a049c4d90a4212041658375043e0b3410c88010f4e02e427889ca810b096c12e807904861ff404381390fc6087a01ac5fb048600d412e8079090900d62fd802504860b4c071807909090096012806d0ff900961218485100e28941218485100e087c3f181bb037a088c11b87590ffe0b94435802b003a148401284e701de234440082190f4e1ff43ed80350ffe201c00e802b08d60f2c36c8212806b0d9c01884d90b0a022419b838d0fca068439840318b2612040b940258486087c3f1801d0a4206ec0de8223046e12143ac87ff10d600ac40080b9012e1ffc4fa829712961acc503897506b628143fe8a410a86090c242880710020e3c1e7871d05c62c5c0c6872513522d9410f87e304462e8c17082df079a0f2c01888010486121440383cd00561e9c10f87e3003a14840dd81bd044608dc3ac87230ffe0b8c172886b0b2612042bf841d10e60dd40b987d50b7a276c01283350a5e07a41f486a5086e0a6421880cd0972262c1d28439016e0e32018ca8509b20f4401a8a15084a02140a4814b04160b041af8b1f1332261423d845f032e220433084cb16de1d045c48b9b12760d840498243090a2d945b78b8917361d045d1893b06c21ffc00e802b100e1c8c61d839307220e2c0928be3124a00c2049c18517c624940494097812e201c40087a701221f6c0a7833709da142410c839d09060f4421c8205029a0a3c05b40978ffa26a44ba8243043e1f8c04b801d0a42121440381bd0e4630ec1118237174627d43ff82e3162e0b8416f886b005620043d3836702e62adc39884d91826009417b858517e62d9414b838f1296281c1e7871d0d660d6c502818d0e4a29042a182a90f8e0d7c23d802b037a1ef45f1880710021e9c1b38521048605cc2418ab7066e032435d84f081932a1426c83d1006a02ac1cb850f084a22340a482c10b5a109c1f9851f02322c7c19c8985019a2964084845f04d6079445f40b98b0a15ec0984097829a164c1e840938e4630ec018cc13004a2fcc42a402b901a0d0c4f74027846e11a423588070f4e2442012c4530fc6090c10f401d901605fc17882510192066400e824305b6114c13c87e302f201e410f401d90160d1c00e880d04a2))))) (q (q (q (ReplayFast.packedGroup 6 0x291c405402381fe202406b880b0ffe15ec40687fd1006137c2c884610046201c0d5874d119208bc037806b00ce19cc3dd84f30b661b141d1848907de1d8c36685d5015a0292011c7ff101603fc40484610b22137c22580d70af620343fe87b1119206e43ef806f00d6019c33987bb09e616cc01186c5150e1224301876281ff035c40682590f65035e40587ff101a1ff40f380d71012291c225874f100e06ac00b82310ce622bc03580670b661e4c505842d0a1605c423481ce81af20340f38343162e2fcc3ff8c3d0ffa2a0c5bd825908e229044038b6506b200bc595864b174606e44db893507e219cc18f8247048a08fc4c280e700c61c74176873518261eb416f827304ee0a2436389f505522f8c601828106f612f45258587052602ac08180ff01ae247a0f3cb17187a1ff45418b7b1006295c34889f5052e0e3c38f82ed058e201c5b384b305aa304c1b882c7100e12cc5bd8b6715062c5c401869114ae27d414b838f0e3e0bb416a864b16561cd423d873f0ffa20340d58c1304b211c43098ba309062614140837b136220d45c38b9b12760d841c681e7041d0dc65d184830dd2261450a8281074e020216ac80d0e9a1ff2163c9f501322a0c58b88030d22295c4fa8297071e1c7c17687ff005e192c5958735091e2d9423d87fd1016203452382590372304c1f88ba309ee30f45bd83a7010228544d88835170e1d1c16a85f70f5a19cc16f82e10d8a091c12280a7130a12645f1892d058e083c58f84cf12ea0dc216aca8313ea0a5c1d38081142a123c5b287ff1016200c0178c13174613dc3d78b170d22295c1c7871f05da30f416a84cf1482292a16acb7b0c962cac39a847b162e26c441a8b870e8e202c523857b163e083c599828b16de117c49d8b8317c60d8429d874f0f62170c23c848b070e2e5c1e582d50b4112662c8846107461d8a247c80d0ffe200c26f85910ffa08c40dc857b003608820f3cb1f10a219cc3ca81e70f39122e3a787cd070e0492242cb1f041d120e0308aac88e320340d584d488d307544a3446785c6153222fc80b125a0b1c3258a1085172dec22f4273851609cc18b445f8e1200c45c3444d96f61d1c39f8b8709662d9401a4031893a00c426540b38bb61aa40594215948e201a101ca591656192c58b838f00c61c74176873516f6235c5258203142a29845c78b91097a1ab410a443d94b22cac5bd811914022c7c31e8b3309962e1c3844117822e15e2163cbf316f62dbc3848b831276249429d885508f2300c6028b970e7a0b1c48f40b3899a1f2a055c57b015602cc4a643d1965628b41e8441f837206f420e41ed8a6607b420f44398cbe1e62193c93b124a22642b48326826b29bc09a8a6c83b7076c3394437900e08c446388e3081d10d640382310ffe231c42081c904a20b6a159c74f101607cc1ed82b704a21e7a10dc3470ffe112c2bd82610f4a13b4539824b04361e5c19c88130a461d3c4c5825103121e7c10b82b7056510ae40686cb1531103e463890104e90fa6023867a87a3192c41a43c9839221e213ec7a509da1e642e1879704ea2314128887904fa0f9c2cc80cd03020cb40478212876f0b4453a88c887631e5c55443ad8f8e12d425e4351901a13b43328a9e813b20343e1809c86171ec42bd844b02ea1fec1a840bd817a1eec1858806872b06e4123821e871b30f440388a708f20d5c29d832b14f50dee1d38a230de102a623d80350e8224b449340238ffe112c2bd83a50046258411987b109be11841cc839f0b22100c03780670f7616cc54388a10152084c1e58514814b10d4426859109be1ebc238843d07ba02921b2c97506b61ff4500842a82df05bc3d643518f9a049219cc57b0e9e112c0ee4329871217d2185c06f14510c261e583090d2e2762184c3cb0cb219fa0eec6e703ba061a16ac0ab016629720f2c2d503ca139c26f84ed13560e0c40142d58f760792162c80d0f822652159c5bf0dd9043611887f102190a765f9880b0b5a0b144b642918ce22dba147c4ed1019046652c8118840708042718a1512c505be14e82d4822b05bc3fd8216817f080c1d68115017d0a0e0ff86910f8d07fe50281fe84d7203413289ba84af284426540eb900e195c07541ff94b229840ff844c84a726742124035963e00d208cca05023108ee5028542845b0cfc1298316806b117c01a4229901a242c20e42279482292a102c65f083907fe5208a0083eb201c5b3871480f32c7c49d845f00f10796132852883c3203419f8265062d027640686cb013906964fe8c130c15068e2fb8096833306e411441558b26232a0a4c5d9000e1e6a098c4c70d110466530842481fb1ffc3a7895d11da241c10b40fb8d1e2dec5c140eb86f6201a061c0811486235a039c3210621013e3ff88ed042e0e4c0614043912e2022013c57b09ee0ec4109401b89d201bc29f4001821206e400d80a306160c8440088070ffa001c2db804f07461ffc01388070b6e00040a685930b3604dc4028803076e243c02182370791009e0138a35079a055433e86eb02ba1f8417e8802804f1ffc3fe8801004e01b403780c8804f1ffc1d1814900360c8440385b7000e1ff4400830b01460254084880b067e06e42fb8265000203ac3ff85b70bee06042e480fb11da202c116802700e612e207dc80309ca03ec3ff814f100a23ec46682610261) (q (ReplayFast.packedGroup 6 0x1ff4541880918261ecc5d1811b01b6037c3d6879504ee03dc61d87a10b2d03de14b8b65013203da08dc0d710120bcc27f40f79482018c46b8a1500d6192c5958b17071e1c74176873508f620242178be317ea2dec10186a30156239a070c263163d006e00d87ff089615ec00a86cb0f4a035c2768a6902d200543ff801b0e9e112c2bd86cb0f4a011c06b84ed0ffa069c07b811b01c2035421a833882371ff400a804701ae006c3ff80f70462069c463857b089629a436587a5079209d437385b90dfa1c0c19682130a36067c08d863282d3201c36c81f30e060cb40d4821281ef112c36587a5148e01440f980f70dfa067a00dc01509da1ff43ff857b003600540b784ed0f4e1ffc0b480d71012094436c84f702e20ff41c5897112aa1c6436e871b0e0610fc2b0857b05e6292406a8115004e16f432186690be9006e40381a70462164c00d822082e300543ff857b09da297a0b7c0150ffe15ec2768ab514bd03de4ac8231034e0a9407b8a5a82d31ffc2bd801509da12042b540d781ae201c54e87ff0af600542768a5e8227201c11881a704b20c842d480f703321e543ce816d03aa072a081c5fb034e264c06d810c81ff06a4522830a81af005440587ff0db2035c235897081af00543ff857b09da297a056c00b0e3a290420440a5909a0f5a04ac29701320802047cb2b162e2c7c599864b0e6a11ec5bd806b089a2e1c22f405580d6246a023c7ff002a015440387fd011e112c3d28803034e011c179874f09ee02543ff8055100e00540d387fd008e08c404788c705e609440e482da812b025403783fd07021e5c3a884370dc60cb402e820703ae075406682a31026222a04ac8030af613b4547408f80aa201c3fe8231034e14644c280e71746304c2598b67008e2a0c5bd880917c609444fa8281074e044c0408a150f6623fc58b806b06be2e1c23d8747173624b449d8925014a0154403801510061ffc0d387fd011e23fc4048785012a02b44b8845d12a902b6404801510061ffc2bd804704a21644179840509b9029661d895f17ce11e42b4820f163e133c5208a4a811f2a0c00a88030ffe015440387fd0462069c28c898501ce011c40489f505020e9c0408a1502262f8c5d18c1309662d9c5bd8559137a01bc1fe82610fba089c4e28467012a133c0358b17187611fc5c38b1f08f61d1c5cd820f125a0c9a035cb171656192c4d140558ffe15ec02382f3100600543fe859100aa23241db80e114c5015600a880308721ffc3d3804709da008c27b8055089601443a7879704fa07cc1ed88c501c20adc12883e70b3203340c0808f12ed015603587ff005e13dc00a88030046015421c87a7008e13b43c28265000e0294225874f04fa07cc1ed80e1056e02543298976814b005440180550ffe1e1401784f70872202404a816080d730ec00a88030ffe008c5fa802f162e2e8c609804705e61a4452b87fd150620245f18251085e03044fa8297071e1c7c176806b0906261414083a7053d01ae2bd8ba318262a0c5b2864b16562c5c401869114ae27d414b838f0e3e0bb439a847b16f602641d38081142a26c441a86a310e6247a02ac8030a021ffa023c803002a13b43fe880b0f8616443d787ff0af6017402388c913c201bc035806714c615643dd819d09121f543e9858b10121e9413d86730d8a1cac1d187f50dc205bc0c88762808f005440187ff101601743d785910ffa008c40380550906002427b80a5002a200c40587ff0046201c2598b7b16ce15ec3fe81a711fe2cac3d784ed0b2223d42d68a83162e1a4452b8483130a039c1c7871f05da1cd423d873f0462015461d8ba318261f0c02389f505020e9c0408a15136220d45c38b9b12760d8414e8be30d9612043af834f01f9029640487a50d96112c3a7809d0dce224c3a887d30e520e641fe83dd03d9015600a880310161ffc2bd84ed156a2a3a011c05d087213dc55540158ffe008c056880706562024225880d0356078405180a5135a0cfc3fe88af0fe22024065801114e6005402a866a815b1ffc052880d004606e44ea80ad101a008c05281b913aa0784065833f107a004400a827f0e7502b65238a73107902960528803004620343fe8591119201bc0f240a5901a06e458b880309be1a4452b880d00461ffc2bd87fd15062dec0f080a314820d6438f82ed014a201c5b384b3065620245f0844b07da1fec2d68ba30e9a120c59589850e6a039c23d80630e7e02044968a15136220d45c38b9b1276304c1c6820f163e133c52589f5050102965418b1710061a4452b880d004629041ac871f05da078405184df0ffe15ec61e87fd005e1a7c05687ff005e2cac5418b1710061a4452b880d00460cfc1328a4106b21c7c17680ab03c2028c2bd84df0d3e16b439a82f3187a1ff45bd842f06562d9423d8ba3014a26140738063010228544d88835170e1d1c60989f50502292c2678b1f041e0a2c5b7893b1706035c5f1827305b5035e1408a4b01ce018c58b8a5706b21c7c1768803125a0c0c5fa892512be2f9c23c8b97171e2e442d086ad07320ab2056c80917c2291c225874f17ea0a140318c13174602b40308394815b261424080d513ea22ec140829e814b091c33940238ffe20343fe80d701fe20240118343014a201c0d58239002e296c339826f0f561e4c0e881d5009205a2052c7ff01fe) (ReplayFast.packedGroup 6 0x201a03ac5c30ffe15ec225874f070e29a41098483061101ce03083448063170c3d887ff0e9e112c2bd838700ca00c202cc3ed100500e640185910ffe112c2bd84df000a01640188039005100c63ff874f089615ec00283a30b220ef406a80310ac21082032c0b111dd017603088c880b3200c4d288d4807317a43fd40318ffe0e4c3f5402d9006295c34881568047192c59589b10cce2fd4404842f17c630f458f820f006207d434780a906562d9200ac80d036201ca002c005002a1ffc3fe825110120994406826704d2097c13a85c3100e1e5200ac80b00b2201c00a8a470ffd005601c800500b2201c00a894f0f4e13b4405825f01ba21ac02e86d90ffe15ec3f780230ace158c4b886d7083e0a9c236832f12aa10fc21d86c5079a19a433786fb0e2e262c1c483e50bea031c08a40238072202c02c88070ffe1b6401183cb111d008e3fe800504b6097401c880b00b2201c3ff80150e42008c401806d0f4e017406e840314b213fc17582f900ea00b44c28a41050a018c4d48235055211f411e857b129e30ec5d184ed017618a45f189f500c900b61668863037600b203ac06d100e1c8440586d9080608d411e886b0fde290427b828500c6253c61d8ba309da097c3438673048e0aa44c2847d00ea014432f890b17c61f7421d89f500c901d652084f7050a018c23e8247130a202c00488070afe15ec36c894f18761e9c276825f14d610742b2855b00ea0f2c1098955087e10ec37d81f317c627d403240758f6e091c36283370b560e6432487f908321bcc2fe824d0535017600a80dd1325016600a81a70ffa1d1201cc80b000a0054406827104b209bc3fe80690ffe22bc10a4005802a20bc00a87fd00da00143ff874f00b21e94276844b0af600e440583a30d9610b452388b1142e16e440381a711d210dc534805d1006051c1c088130c66148c19c86c503b2075c41180030ff21bcc05f8565090e0f0c07a405d80ba084c24183810d8a25c42c88a3680b3005441780150ffa1ffc01c880b148e201c40681b90e89011e1828806807300e44058015105d00e60028047100e1ec400a80390aca157c2aa805901ae1b2c3ff844b0e9e01d202cc803008e201c00a80390abe155400287b10d3e1ff42b2845109d2170c46487ff02ea016203ac0d509a500e603a8005008e201c3d880d709da1b2c0a487ff0af6112c0f98a690df60cb401c4075802a001402388071006137c3d887fd09d2170c46487ff08c205d4472805989ee234c24540478ffa005427481a710cd006e16f82eb05b1001600a8005101620ba002c015101213a43fe800501ba051c02387ff0aa6158c2b3801b09da2ad41fe83ff071601640238a9c80b3201c3d386d900b2107c20e85d90452009c4b786870ce610fc4aa843b079a19bc3348a87027604f412280d5022a236c37d8328808f0054023880b105d011e00a8ba3101200140128b2b028e006c2748be301ba2dec3fe88c9162e29043258359008e201c5b287ff0046304c52c89f5052e018c38e80950e4a1cd423d80750ffa001400a880909d22324012801b008e201c3ff89f50046037404a80830aca296436c8ba317c603cc07880ef1876100c4d487ad150e20bc27f823d046a0b7c0c182f9055201944c28247036e00b4468408380361ffc276846e80eb25bc09d813d13521eb441784ff05be2fcc17c82a904160b0404c873f149624b453087c700d62e1c5cd893b124a215461d81b9008100b603a802d0106054a032ca4106b20a5c031871d162e1c9460984f7100e1b645b28281149629843e3808f096a01941e5888e80cb201c3d38a41065e242c1b38975084e019202cc4f70af61b643d384ed01e610741028229004e1f741c5843f12aa10ec54383cd0cde19a42ec87170df60e2406a85f50229011e00a87fd034e1d1201cc7a70db226241094005800a201c00a87fd034e1d12002c8030d22295c00a880909d22f8c5d1803918761ffc0178b2b0ffa232458b864b000a006c3ff8023100500164058bf505e610bc0608c1313ea0a5c1c7871f000a295c4018691052e0e3c38f802f002a13a4464864b162e2cac5d18b7b09062d9452080ab00c6247c04c808114961c9453087350f8e011a002c98505020e9c04087250e6a25d452080ab1496001453084550759011e23d806b0d4500e600a80dd0072006c01187fe8073202c28d401b9012035c40680150ffa06e407b88090ffa0054274880d03721a1c1f880dd008e005406e803905a6295c00a88091482200c3fe801b130a27d41408a4b14c21a4440680e706f613a42018235037219cc12283f105be029c46488af16ca1d341ac871f162e018c0408725174630f45f18c13011e12d44ba8064808f21b418a833d063e011c02c804081ef201c3a240d780560052023c84b144d00e6406851a8037005440689c8802b1ff40238039100e035c08d8a750702094412f87ff002a069c00d80cb068e0bcc0b481d50546202440980f682d3201c4048231081d046e02387fd0072201c11881a7003629cc08d80db0fe2088208dc0d705e60b4207bc80908961e9440381a7086e1b9c103888a80731ffc023801b01ae0d1c00a87a70072097c128880908960aca01cc0150ffe00e4225801b008e035c1a387a70af629a453382b28073006c02380d701960bcc1a380390f3e27d43ff802f14e6))) (q (ReplayFast.packedGroup 6 0x202c12887b3007211d44fa87ff05e6304c5f18803024e16443e283e30a8e00a4292821714ae0a5c4018691018e0f8c3e28b670c962c5c595880b08ea08c42178bf51746290403180810e4a1cd423d8483130a0a04525802d00d61d0449687690202069c360880b04a200043ba8787067e2244150820903d60734112804900de206c0134101817e093c05d86451816191c49d898116de083c58f84cf1506159c3804073802a202440582510f6600e43e987d5000a01cc047807481ff0d5c3b540f7924a1daa07ac92517f903be5c48b9c81af2e1c3a340cb970e2e72063c38f0e3d002e005871e818b0e3c38e40c180161c7205fcc3b0f1d02f661d8712817730ec38640b7987a1e3a055cc3d0e2502a661e870c804f009c40040a790ba076a032c09100c9027e34a811c8113004c044409d951e201204bc22d1019016e02d810e812b1404402408f901609443f0867903d60e0203ac3df0d82195c27687ff0af6200c09387c50b220f8c2a084fb005214ac29c889507320e4c08083bb05361d2c41c816311a501ce00a880910160bcc03980cb00e901ce0028015101201cc276880b05e6200c3e2859107c6149403ac231034e0fa2039c0151012202c128882f000a203400a8809101609441798023076620343f08a3880472a0c0028809101609443d989f5052e304c04c8b2b0c962c5c1c788030d22295c38f82ed0e6a0e9c58b8081142a008a01cc80d1016005440482310362274423a803901ba146a01cc8030b221ffc0bc87f28047202c5d18023099e2904525403188f61d02010cb170909005601080b7002a008401c8005101a13b44a0825f006201d43ff4039800a1b0400a826510160e8c28e4021800a008401c8073002a09bc13888070362043401c4073885606f447f4039804220b40024021900e08c400a825f0072001440582f304ca09a41288a7508ea20343d286a10042230411180df0d8a24dc4c787ff05321a6c2258275093e0e8c2dc808f0fb9008600280390d8200544058265101a097c40384750f4a1a843e987d514ea094413482670062032c17987ff0af6112c13a874f0dce16e439988c1036a037c01081fd09221ee41d180730bfe127c0478a9080e701cc2dc87ff0e9e112c2bd86490c1e0eac3068515152210cc1e38860811f15842ab898280e71b0403988a503021a340f782a3082e0a6c15e405d8f2e160a021c6c107c9005601880050ffe15ec2258a69002a1ec41ef802f0d82010c3e685d703e607ec4aa83a30dea0f92021c00507be1ffc2bd844b14d2010c40582f30766060400287ff005e1b041d183e512f601743644043901a1e5c03a40158ffe00c400288070462010c0478015118e02540188113011d025621581bd03921eb2047c0430ffe001404a8043100e1ffc2bd844b14d21d3c0188005117a0e8c21685b90b7e13ac29187fb01061b2439882fb011d0256406842b0d9606f40ed8436811f14c436085d7115218e2041c98b01aa28aa021c0310086201c00a81a7000a1ffc46388e303b5010e403880b05e61ffc2bd844b14d21d3c0188043101a137416880d50435010e405847505e61ffc3a7844b0af622f429187fb09ba262c06a818912e6202c179844b117a167448b804280e71b0431f4039807201cc40687ff089615ec5348031000a13b44a08a6700eb202c002865708961ec40fe82b280e71ffc3a780390b86112c3d8807304be09642d340738072001403a819500e501d63ff80390062202c240897b00b901ce3ff844b0af629a4275874f01fd01763ff874f0af6112c06a880b05e60ecc0c087b1151a170c0028aa70ff623ac3b080590e860ca202cc0d50ff623ac10b4039935e201a018c005100600c401c807309be017403a83a3013e016203ac80b000a200c018803900e6164426f87ff0af6146c24080dd0ae101ce40687c51289017603083448073201c0188803000a00e404e83a300ba120c403405d851a01bc45740398062200c002803900e6202c02e880680e70d441cf83ff05190176132880305e600c43ff857b09be13743e788ae8073120c40340319006137c00280310072027c02e8231000a200c01c81a707460a34037822080bb201c1d18059851a06544b84039800a00c401c880309be250403083448073120c40340319006202c0188039100e00bc3ff40398b220bcc26f80050072164426f8265017a273a01cc80d0f8a1e9401c87bb05a229d412f86270db900e6406806f07fa0ffc31380728063202c40184df000a0174018880300ba001401c85f900b208c403783fd115e01d4110405987460a3201cc05d1006164400283e30d82137c1d1828d0ac215441ff80390f8a049c04b80290ec60ef42218459131500e600286c11016203413281b1007100c640383df010615842a883ff074600c4119800507be1ec403783ff044225ec1d8880c806300c43cb82b903f500c640380050d82200c1f183df0f62164440582f309be203413280310bee234c524812308860c94062806500b2085c2e584af07c900c640387b11006001436084df00b200c2041c00507460a3203ac1b5101a1f14039c797033d017640582f31006137c002806100ba01cc40687c50f4a020c4ca825f0daa01d400288d314920b4439881410ffe037c06d85510896230406a830880eb1b5436980050f4a01d440140838906) (q (ReplayFast.packedGroup 6 0x1ce17980dd09fd006e00d806d1191006e3ff806d1012005c406801b09ca073440387a704a2202c3e18a6b037a1a1c32f825f0db221ac12d8003174629044728073152a08640b0407393ea000c06e806d008220240858be30442087c27f87ef046a0914175820b0582020200dc7ff105e2fcc40580dd1012006c001806d00822e8c085864b16562c5c5f18a41002e203427281cd100e1e9c5b28a8511ca0b4c4d484ff07de0b8417c89f504160b0414b8063018a0bb439a809900e6235c5bd8a1503850206595864b162e000c5428297018a0bb439a806317e6202c0e68b65002e020450a806b006224b4022893b110a2dec039c5d700e6072207dc98101f603ba086cbf3101612c42d0810c8393005c40684e5039a201c3d380dd00061f1432b86c107c6225429a88cd0391070e03581c2839b08c40368402839726144ce83648393259c1e941c587260eea0e1c6b7125a0436442810c8377202422581850e9e0e4c0ee41b78e5e119205ecb2b04a6238405e401581fe00520bac26507060bc407a40f7816e05d412740458c8e03dc02241b58cbe19744f141ab927627c40d5410d8ed204320cec163170622144968913145e00e60118038821b02fc49d819d049d02f632589f0808b05b405e80448073067c01c8bf3085e04320d5cb8312260d840cf403981fe00e20cfc5490eda02fc12780bb02da05bc05388dc833b066405d4039817e05b401c41998c8e05b20bdc8dd02f5029e0538be2818310240604195879e03020c8c4a5079d063e11d8424831b29040624179965627ec0bc416782720a42058c0b113e105460a8899102cd06262f9887b0595060e3d8849506e505ee60381a4813f0de4268809e82f3192c12b40ab8966054200ac16d015600520bac0a902e323740b740a5812202920b7cc0d0b0102f660580bc8157302c055416d9816160205bcc13016d02fe60980be82d3304c32840d78cce035a0b3c4c101ad058e23d80d682af199c39f415389821cfa0a8c4c10e810526502818c828719c426541418ce22dc202dc07100b504de1aa8028824f25f412a407b901a1e9c272807a824713142648300823b00043c2816082372dec259888481ab084c46980d48227247c442411184862432058c11911c1029605884e50149043e40184e50f86286447a40a588c6166c052410d8b4a2022082c1031275029e0538be0820712cc4c040a187320282080cb830c9627c2062c063018903e61518869054103d60e281c30c4503b650387ff13ea1acc27c40e18ebe0ebc55540df81c6283206dc7bf0db503563cb85b4818f03dc3b685a517e9029e217892a811f12ac452408988c61d7c1d1859b07e501ee40687c500f501fe1e7854e80f7195c35e407596ca01aa022c0bb049d010609d899e802f005c3ff402781c22cca010c6c50701005e3a68016803f01fc49d40178006201406e8027011e291c12c8017026e05440a182d3003e0b840dc8040803f01b40dc8686802f009c044808f148e0964001880501ba006c3258045002e295c4018691018e2a1458b82ed16561cd460984e713da29040318081142a26c433380750f860c343d388e50a360fdc27f82d307de2fcc17c89f505c201ec4548ba313921d14339806d130a2d9411f840310220a0403582c10d72082c498874100422dbc4c0893b06c21da400f83930732187431c85c30bae2f8c5bd8322803f200c003801f0f4e16f40538366803f1f0c50e85f90f4e001c40187c31106254c00f8585042e0cdc2de80a680eb000c4028027011e291c12c80dd09fe0b4c17c8074814f0f2c29788d303d20d4a03dc10500f628c203ac259100a037403681b910220fc403a408f8006201440381ab0e8902260018721100901ee03d880280ff27c44c0407585be1b1c11f84ee80b30a6c10b404593ea0a5a013c80b0006201406e851a803f200c22d807f09ce149a00bc80501e620c200ac0a9049d00163ff80750e960c1a001c7ff000a02241ef8003002a20242eb8017004e13b427b838b0db20b144d5801e804f005c0dc880c803f13dc0e186c10af60f7c4ee87dd043a0df43f884ff07ee05ec1fc40178006001404485d70af60f7c00a8809002e13b43e086570f4e00241ec8a6b09ee0e2c36c857f13ba1f7410e843f08760e2401389c30092007c1188a7d014e036c52d401f8f5a0b944c580ed01aa01640c780eb0b7a17d439b81f0802f000c0028089005e175c2bd83df008a0054404880d04b2258418889ff002e03e433987ad03d60b941438167128e296c3af87f104961ae402183a5011e007a06dc16d03a5023e14c83bf0fba0fe2044c089002a202408188068113000c416800480eb1ffc07684450222262a039c3990085011600288d9000500e605d824e805b1db407b842f17e5008e5f380f480070054404880b05e613fc00a88090006008c4058251000a037c06d8679059a07ac33940239012202c40382f309fe202440582510f66200c2c884df0ffe00bc2bd800501ba0984011856b08e61f5403a40299656192c39a4003802a2024405800304a2011448280890639000e00a8809000a000c40582510cf21f840f583808007202c23a8803002a20240018251105e24543ff400390160054404800500721f543e98003011e001400a880904a21ecc03a4003802a2024002808f000a01cc00180151012) (ReplayFast.packedGroup 6 0x296401c882d003d00e65bd8721080626a458b806b047a26c406b835b01da10f405e893b06c22e0c0298be300ae00e407983fb04b206e40a5833305a5015e4898a81171e045c5c84053900e1ffc365818500a21954025c3930249010e118806d0805007e401880b068e1c84029806d005a136409d87ff080626a400f80f307f609940dc814b1056036418d804a803f2e8c00f8721162e01b4401802d09b2290400b8a0713ea0a5c3ff86b310ea2a1403f8a15165626c42018b7b0c96138c014805316ca01ac06b88070f4e2fd44058585028604bc03986cf05ba112c031401f80a6200c03680170ffe00b400f84d907460fec0a6880b0682099409d813d07d610a402c83f30086202406681811352015a00fc05316ca2fd44058a85100601b44fa8297002e281c3ff86b310ea138c014802d09b2290409d8a5907d621bc02c880917c613fc17182df05de007a02cc8070cae1e9c45685850ffe112c0d1818513120e4c1c8883f00be03ac4be813f12ee0e2430284ad011d014e0368231080500b603680e301ca0444401801700a620b40788b65150a01b44fa8297140e1ffc359887509c601fc50a802916f61c840358163100e291c3f18687162e1d7c1d1864b1656038c07282611746100c10f8235047a1b14122824707ca26142e689bf02de02c4470893b13e20d845c1802d100e1ffc365874f00a2195404d402d97c600b43af87ff03120e8c2ed85a1098e0e4c324837502160eec2cf874b0eaa0162016c9130072008c07982590686108c1b5802d0f6a24a416086c702da0b6c0b482e7049e2fcc0bd409b82160492029c80301e22d94542806d13ea0a5c00b8a070ffe1acc43a84e300fe2854014872100d6044c5bd81630fc61a1c58b880b068e192c5958ba30806087c0298235048a26144df816f0162238449d89f106c22e0c06c8251021a03cc21187b5013504365b2864b16561c8458b8017150a05bc47089f1140e27d414b87ff0d6621d403f8a1500d6201c3d38bf5174629640d4819f021a014434189130af225d45c7820d04920a5208bc20d0da21ab408b412f90061ffc00b8a0713ea0a5c35988750286296458b8a8516ca26144df80bd00fe28540358bf5021a072c2bc40d9847a201c3d3880908821d3c02887f70d0619541e588d301b1044e5428017140e27d414b87ff0d6621d403f8a150e4203c45b2806b100e1f8c2718029165609843478031025e202c12888070d1e2d9403686870e422c5c3258ba310062a1400b8403043e091412381eb130a0abc0b788e113e2260449d8113028a06a2097c0f116ca2a144fa8297002e281c3ff86b310ea138c03f8a150052201c347872100d600c432b87a7115a2c5c5fa864b165609845d1880917c2054c3a7892d11c2042c4f888bb1302070c3b4893b0c8e05b40b4824f034a301c46e89130dee15e4401806d002e27d45428a59140e0d1452081ca822708f440386570ffe1d3c0d185c30fee042c19d83cb00bd03c607180e500da230204dc6c70135021e4ed88ec80bf04d4089405380a6091c036812f01ca073428680f112ae021c02f41cd8fc6171a0e4c8090f4a01b43ff84d905a2161412f8275037616e44be4173825a0564284416191da05cc2b7814d020d01661b48058819705844d340b196f6032c5c1899d016106a60d4880a8387005c4fa8297129601fc50a89b10102054c470408196ca20d40408806821b2d9440386f701de24ec2e28965033d0376496810c810305444f88081008a1a3c43f4073901210bc5f18b65100e2dec06e8163134e01cc09c41c187c61f1444a40dd965626c447080dc826b1b4c09a41a997ea04e20c3c80d01e609941c182f104da0704311416f94b2281c4fa801b137e094a0b0ca5713d104065bd8b650202032a0a9c01713ea0a5c4a586b3140e0d6c08c414394b2050a0a3c0a902da05bc2d28bf511b9050e520883a8033202c108891f0b421f2c00c839b059e1b0c066867a82171ffc1c984c710b2042a0a0c9bf031d042e08587fe827320245f1842f0089049e58b8b2b0c96049a059c5a101661a22093c8e10101031609c816701560312089c74f024e044a09ac74f0f2e049e41f8391088d044e093821282170e4c5294069901a03cc3a7830f0926173c026825f04de09c4051880b0fa201a41c984c70e9e112c0c284a304c202e2082c59b11f503763258080818b0414022408196f6095c06b80451276046c0658b6513e5010615b846511cd002e401869114ae002c14b8875074e030c3928a1506be054c4968769137e28040d68143110a24ec323816d02d2093c0d28c0711ba244c5c1814112ea0bfa00dc085140e1ffc4fa86b3137e27a200bc06d1192006c401800301ba01b40a383d30b0a1ffc00b880d0c6e073440387a7008201441b1840300c71d3c2e181a9047a1a0c208839307221e5c0f981e9030d010600b8081039a006c401800301ba01b440484ff05e62fcc17582f917c62cac4fa8297031a2a1458b82ed0c961cd4520814707a6010452c8b65003f2e8c3258b1716560a5c031813d1352082c16082a908fa026450a883b00d6269c01888e1003e0112040c7ff002e20340e688070216203c404825f110d01ce09a89b3022624ea022c92d0089006e00d8017039a201c04087ff002e20340e68807003601cc443825f105d0206405884f0ffd)))) (q (q (ReplayFast.packedGroup 6 0x234c1ee83cb0ada0d9c4d0840711da085c2ff80a080432a1400b8a0713ea1ffc359802b142a2cac00f880b04a200b449f8b17136210bc5fa829710ea06541aa8029001201b44c28021004e01b40d38866804f203440387a70746166c5d1864b162e1ffc35989f51656281c2148403150e0fcc11b845708ba0afc2fc85f711a6242c02283cb17c625d41b38081084e009a010c0090ffe203429b8039001214dc05780170746166c4c28ba3150a281c4fa87ff0d6600ac50a8b2b003e202c128802d127e2c5c4d8842f17ea0a5c43a819506aa00a440684e500da00840968975148223c417e8263032e1e945b3817917c6031201cc807079a0bf2016c06d0fc600b4123821e805b012400b82610ffe0024082880b003e00b45428a0713ea1acc0158a1500722cac58b89b10fc610bc5fa829710ea06541aa802900da02bc01f4049802e09843ff8009020a261401c880717462a1450389f50d6600ac50a8b2b1016007c0168b171362192c3f1842f04a22fd414b8875032a0d54014880d00da100c10f82370d8a17b42fc85f7009223840408be300a20112024ca0713ea26fc54282970ffe1acc43a8a41031d011640384fd116a207201fc0910746166c4c2880d100e1e9c5d187ff0d6627d4201821f046e1b144ba80eb0952098c1f081268073038c072806d118100b63f189b880570a5c43a83cf1482235a00fc7ff101a007c03682470eae006a00fc80d1012202c004806d0b36007c40687ff0036038c072806d1181007e00f81a710cd007e464802c803701b446480d90805002600f87ff0036200c0048039100e00ac523403980da22ba00fc7ff00360024401801f0072201c0128a46807301b4514401f802e006c3ff846b0012007c55a84ed0902200c079806d02120b0c1098039009a13b43ff857b10121e9436581ba8073201c3d38007079620dc33f811f06861d7c1d1844f03be058200dc8030012202c13280f30ffe00fc00d82f102ea14f407a80df0072009406c886480370024401880b01e6099400d89fe807301b41bf401b807200fc405801b00b21f7c004401b803e202402d801a80730e8c3ff801f0b2600fc24088030012202c1a0826501e601b422781b90e42100c41580d9007206e43ff80170e4201b420180d90002202c1a080f3100e060c003844f0b260e8c51a84f7105608f42bd848104ca03940718129008a0cbc025804902ca144c15a817d1479012e3ff843f076a262c25688ed13b60f92022c3a30b26001c276857b090225c4109841502aa0f2c083813107e900e6437842904ee02d41f2401b900e1ffc2bd88090896299c44340098012200c012801f0ffe15ec406801b1012112c443805b14cd006e00488e9100d002600f880d0072201c00d80550db201145bd87a716ca005c3ff89f5029e11ac004880d0ffe11ac2bd88070f4e13b4365804b00b6014437c811f0426159c1e2400997c60024240875f101a13dc501890b0e221c64248400980120e8c2358481100e1b643af87a709da164c27b897101c2242c41b83cb07aa104c33f81df0d250026595864b162e281c05682970d6621d403f87250e6a20342bf846b09022e8c3af89850b260e8c004837509ee16344df80e10eb619dc48581ff07aa1adc03580dc805b005c1d188070b861e9c036886f08060b94016844910421afc12f818b02ee12da016c23d0746201c2e187a700da00b40de865d0cbe087c02386c50bf212a41a6402d847a201c2e187a70fee28cc1e5802c80370114405805516f6203401c880716ca007c00b801b00aa1ffc00f857b101a00e440387a709da0144225806d00c6100a00dc80900b22024595864b162e281c05689f5052e1ffc359887500fe1c9439a880d0afe12040a78a59130a164c00d89bf050626c403580d700a600642d08765130d016600b801f0ffe120403682470746164c3ad8251100e15fc2bd814f0f4e13b435d821f05ba1f8c27f8a87035e1b0c08582170b7a276c44d8411066a10343528497094d015603688c8808b20b401c880d1016007c3ff8045101209443ff8481029e01b42c983a3080608f407584c702161b0c51f405380fe1acc5fa880b130a26fc5d181ff00aa04e2023c7970b06084a022c74f0af6120440385c30cae1e9c456806d0fb203f402c82990d2e022a021c159025a145201fc23100da100a01cc23100da100a016c5f900ba234a00fc01f101a200c0168871074601b41fd814d01e61ffc05c844f00560b240dc83431012097c1898505089605cc0348046802b00543b680a701ed00b6016880701ca200c00f880d01e6038c135880b0ffe00ac523402d81ca200c00f880d01e60b2401f85b2803f005c401806d140e27d414b87ff0d6621d40a18a85005a13642c2813d0276007c12080390086201c5b28a4708a613fc5f982e905ee0aa416089a70e9a090c10580450d76014c5f1404590060bdc26c813d04820ba4154804511922c5a022ca8513ea0a5c43a84e300fe285423f8a411746296401a8031008a24ec4c08167035a0d6c500404b8ffe1b2c0258184808723a400f4039803e200c01687ff1016114c4e7880904be00e4443880680730bc4036845301be06cc10c81c8803f007c401806d0ffe010c4038a4716ca192c54289f5052e005c50386b310ea138c03f8a1500522cac01684d9148204ec2c28ba30286) (q (ReplayFast.packedGroup 6 0x63fe8045100a2004276801300aa015c40387a70ffe1204382857b0f0a06ec0008007037201540378247043d001e1ff8971009e10fc3fd898b095a23b42de8007037226d2003c8050b260e8c00381b910021e9c064801f07ca014c54e823d010d015e3fe805500de22ba02ac8010026011440284ed0fe61ffa009c0450b262012006c7fd001a004c033837e80a704b409085df153a19f2027c8050b261c141a5878512aa25c2026c64b16562c5c5bd89b102ae035c2598074809707a40e386be8093209c19840458ffa002440040418d8228d441283e4807f20343d1890b1285000e00187fc807b069c47f403b8502281c359814080171ff40058009100100e64e0840080372cac00d4033962e2a0c0ca82ed079e20242178be311ae28541af86b7125a1da405f824f017605b4323893b110a00d40c789f506b5006e58b8735003500564058809085e2f8c5fa8b1706be1adc4968769017e093c05d816d0c8e24ec442806b006a0074065400b8ffa2004402858f0ffe0324037800b034e08c4110400b8f861ff4400864b1482000c50380c115061f143ff8095100a163c064806f11922c5c17681a109021dec3b7877900162cac39a87d30d662e8c0198b7b17ea1efc4038b65114600644fa8b2b162e102454182d711ae285400a88e106b6063a005c7c30ffa20044648003101622741a4817f138a090c17888070d7623944518251105228fc00580cd0c5e18c41f9403791922c5a019c7fd0efa20043ff80090129000e00480031009009e41a89f1004d00b63ff83930fb100ae3ff89f5052e252c3598a0715060d6c08c402397c2202459583d1110a24ec47089f11706244c01180c7016e051c12740278156040c01340298ffe262c21886ab0245009601a88e1110a27c449d8b8312260092010c11b004100961b0854901fe0092013c92d12761da43238025816e05b4054824e80432384080401f80122014240857b14c6088200bc5a10f9625e2005c10b0dc900263ff800b002e00243a6880c802f1ffc00580170e9a2032004c009003e06dc404800b004a043a00bc00b0e9a002400b801f014a002c47488070f4e22cc3e184e50b36090c231806d11861b744048021001601b407280e30221008629083f30d760e5c1ce821713be0e2a00fc00b002e009c005880b05e2037c036801f09fe0394088401f9016007c12f80210ffd009e12188e910160bc406f806d101a061c0dc80d304ca0cfc29e831900660e14067879104560c5c01e80d104f208d415d40219012002c4748887100d007e00582f101be01b44e780e50221006e47080158c961adc03588850355002e00480170ffe022400f87ff001201b400b880b04ca002c26f858f090215ec0d0833f002a201c00d857d126a01dc095847708520b44051869f004e1b14320815f074613dc10b85c90ec5006e00487ff003e202c0058015100e1e9c010800700da23242bf8017034215ec240858f04ca100c23b801b046e1b142f683a309ee1e644698037005a047422e852f042e0cd406d88f70d4a10c2010c4df11c90056036801f0372219a005c01f101609945fa8017140e27d414b87ff0d6621d40ca8b2b00121a440368a85005628541aa8029001606e42be88f91262290452b8a2d174601dc45788c9130a201c5b28b1700d626fc32588e1140227c40a881ad0af21bdc077893b06c2005402b8991122500562a480148017007c0368345002e281c4fa87ff0d6600ac5428a15165601b44058021003e00e44648b17136206e43438ba30012139440387a7000e290419f826517ea0a5c43a89850b360e8c4df803b031e17e42fb82d3043e2384201801b0852113c16f8245046e10bc1f983e5008a115c22e818113b60ac45f188d311be109c44683cb0082136433f800b0d0a2dea01cc01f00da22ba010c01f0012202c3ff806d002e09840108345020a01b400f8807000e1e9c0dc800909ca09943ff80170b360e8c3ad803b0bf2087c201801b089e08dc51a802d042e16f44ed8367066a14bc206815f07961a9451f88d3023a0ea436f843f13cd00b63ff84c706ee042a010c01f00da22ba00fc7ff0012005c044806d1192192c5958b17002e281c4fa82970ffe1acc43a819500420f3c40b87250e6a203401c880716ca2e8c4058009003e06842408691005a202412880270b4200fc5bd86b7035224ec442806b0f8e0d6c520823a807f201c3d38657115a1b040e04027804e1ffa01cc06d0462100a013c4bb1546042a010c7e30042091c3394021901a1ffc00f806d1192005c0048021100e15fc5b2864b162e2e8c0d08481140e27d414b86b310ea06541e78b2b0d22261427b89bf02921c9439a802716f600b401c890b0c8211743b280b30d6e06a449d888500d61f1c520823a8073005c004880d003e1ffc0d0806d1192163c0108807005a20240138b7b0c962cac58b8a0713ea0a5c3598875032a0f3c4c289bf02921c9439a857f0f4e2d945d184810d2221dc00c86b7035224ec442806b0f8e290411d402d8ffe13dc3d3857b06da112c3a7805100ca013c3cc80d4804f1c042b3807a804301b407180e51181007e00480170ffe02243ff880d1016007c0168021004e120c40387a700121394472402784a224fc00b8483100e091c004806d08522a1c16e86bb100e1e9c272859b07460fcc22b845d057e) (ReplayFast.packedGroup 6 0x164c0068b65100e1ff4225843f10122f8c003801700de00845bd88c900d60134496800f000a00840528a830006261404287ff0d66281c0c889f5137e052450a8195026e1ff4402801700de23240268b7b001a201c27b843f000e16dc046844b029e06e401381930052003440387ff17c62e8c4968b65014a2a0c0018005130a02143598a07032227d44df8149142a1ff4464806b100a13dc240814f0b260e8c04885a1110a24ec05c8853089d00a61c480e8804f003440387ff017a06e401380a50ffa201400b806f119213dc21f80070b6e053c01c86b90805003e039801100ce006400740278012029440280a30a0e28ec2f4808b0c2900863ff80a5100a13dc21f8007089620240a785930746003440385d3105a1b041b7875310160e2451a80a3143606e404340178896202405288050902164c03f80ab015a139c0318802800f0294402859312e202d2002c7fd000a06f428c82471066087a002c00d100e1ffc00283cd014a20142bd8481000e10fc4c588ed0b7a029c00880731436053c3fe8061002e027c123889a802f2e8c00180a5100a053c00688070ffe15ec2408007087e0ee42d080a7009e2fd45418a0713ea0a5c4a581950d660f3c05d8149142a211c5b2864b0ffa2dec01389e1003601ec0154007814a20143ff84f7001a201c00283cb11a60294402814f079a1ffc053857b0902084c03380290006029400287ff0d6627d42258a41000e008400b402993160ee447685a10b9201640108027974602945418003140e1ffc4fa82971296065435983cf014e02ec0a48a15108e00345b287fd16f6278400b80150d2200aa010c00d014a2014403814f079a0e242e98752800b00143ff800d014a2014053828f100e286c0398011005a10fc469844b17c619fc0018a0713ea0a5c4a5819515061acc1e780bb0292285409b857b0902053c5b2864b165600840ad838900a200a40528805014e0a3c0288003029e056c1c48be3140e1ffc4fa82971296065454186b3079e02ec0a48a15026e12040068b65100e192c5958ba300920e6c0858619162e01ac4d8801711c21a3c45289f102a21d7c4c0802680930294402814f02b60e2410b819b0816106a014c3d10b560d9c02a812307420e442508ba3002e185c34788a5162e00c43af805a8043000c00688070ffe0294402814f014e01cc0088a1b0cfe00845bd800500962a0c50389f5052e252c0ca86b3079e02ec0a48a15108e15ec2408b650ffa0124038806700aa1ad45d180290896005c4f0802b0d22163c00c80148093001446987ff014a0124402405b91c224b44f8887f0171014605288050ffe15ec0158407013900b633f80a5100a1ffc2bd8481029e201c1dc851500521ad42a2402186f2027c1cd8649038900160068807014e286c33f87ff0022029440280730af6120401680210b1e16240158005002d008605380a5100a1ffc14783fd0155005e0068b65014a2a0c00187ff13ea0a5c4a586b3140e0f3c40280a70176052450a83d1165628b45d18be30ffa00440ca8137100e01cc0a7864b16f6278406b8b17125a0084470893b13e2164c5f18805090202e43af801703390046052880500221654058402d801a201c50d867f014a2a0c0018a070ffe27d414b894b032a1acc1e788050176052450a884700e615ec240814f16ca192c016844b00ca16841bc8ba302661ad40578b7b0052006c5fa81f91019012e4038a1b014a201414787ff0af6120440480b300b6170c028874f08962a2c1e581bf0a2a012c0ae8082817b099412c8a471015029e3fe80610689000647089f11706244c2e28549004a1db405381710001008e0068b650c962cac012842f004502be0018a0706b6029454188050f320462040c5c50171003e442800e804f24b4007c93b0171003605288050ffe12042bd80bd015e200c0068081014a20143ff857b017a0a3c52f400d814a20143ff857b017a02fc59580a5150627d414b8003140e1ffc3598875100a12042bd80bd015e080450a880906b604645168be10c96138c39a87fd174606c400780c104ca16cc4058bf3001a291c2d28b17004d03063ff80bd03620294402857b0012297a05fc28f14bd009e4708026817b01bc3fe8231080502e65f1880910162fd421780b8817727d41ad4027900e2d9c01340b98ed20664000409b900206ec3ff40098f260022015c0a5000600aa004c7fd00122012000c001013602fa00fc7fd003e2032023c809008e203205bc7e10ff902d6052834a815b029405640a984be02a2059c8a3101901fe052807e81630294382880c815f02944cd40ab814a1fca036c1b90ffa01bc03680ab0ffd02b6402857b09ad0006000824e815720142c8807f100102a617a82da814b00243fe400181760004054400b80162032011c001004500960008024804f000401340a1836a203204dc001016d025e070880c812b0004139408f81d62032045c00103c1021e0008096810300044e8407f8192203203dc36d101901de000893480eb13ec406405180a22032039c57f101901a6531880c80cf1b6440640658f7a2032031c001136d017e27e880c80bb2684406405989c2203202bc90b10190156488880c80a71bbc406404f88d62032022c65f1019004e32e880c80231f54406400f801e0044399400785ae281c541835b031d000600087fd1411))) (q (ReplayFast.packedGroup 5 0x1ff4400874d0001002607c880a800b0d541af8036800700d401840018006281c0028985010a06540c880a5100a164c1d1800d16ca201c541864b0ffa2cac5d180090bf217dc27580010ffe27d40a786b3090215ec05583f3130e001c21f89bf029201bc22e85a10eba059408c8a15026e200c5fa83d1006200440dc80bd089e232451d83e50086045404d8b1710b6172c5bd80248023029440280030ffe12040028593001217e42fb80070eba2fd45418985010a039c00083a307e611742718a0713ea26fc0c886b30292285408c814f001a201c4c385a117462d943258a1b0022006c5bd89330081004630086090c0e1ff411985f70bf2000c05288050b260e8c4038011002606f402280570442123404b85dd016e200a009c5f90bee181c30486010022201c00180a5100a164c1d187fd00ba0f2c246809711a6202c10e816b012500464038809008e01141e5881c8003000c3af8bf51016002431682f50bee029440285f909d622a45d18a07000a261404281950322164c1d1800d16ca201c541864b0ffa2cac3ff89f5029e1acc240857b0156001c4df814900de10fc50a81371192100c4c583b900d62c5c11e84ad0b422554018825f01520d740088477067e06e4520851100ee00ec0ac80a311c227c407d893b0b8a000405c8b7b012a17c40f582aa80231ffc05288050006053c403857b090210fc1dc85a1140e261404286b317ea202c5b2808f00a62dec5208032801f0294402800300fa019c050879913c5002600180a5100a164c1d1800d100e1ffc240857b09ee004405e81b90012297c03783fd001e214c227400f974600345b28003140e00144c28085032a029454187ff0d6606444fa89bf0292285409b8805029e201c2bd8481001e0ee42d087fd002202f40dc800914be01bc464806b0062004c05288050b260e8c00688070d820ef40ac851080272dec442893b0b8a2c5c4058bf51482063c0114011800a000c0528805029e1ffc2bd8481001e0ee400b8b7b001a201c1d1859309ee01fc1fe809717ea1ff403485a11506281c4c28085032a1acc0c889f5137e052450a8847026e2e8c5b2864b119201ac0188021001a201c00183a3014a20142c987ff09ee120403f83fd012e00440398a1b051e053c2bd83b90b42262c2628a83140e261404281950d6606444fa89bf02922854423875b16ca16dc009802d00720f3433a86110bd623b42e480590ea617d45bd81f714de0052010c97100362214015893b00f6020200bc00d100e286c1d186c1126622b41de400f8006281c0028985010a06540528a830ffe1acc0c889f5137e052450a8137100a13dc240814f1746) (q (ReplayFast.packedGroup 3 0x9a001c7fd100600c400188c900de02b44004003900e200c00687fd100a201c0108b17006220245b28a57050a0634401859117462a0c0058033001e0e9c01782f111fe05fc0618a07011200540368013142a0014001801116f6008c0f180cd0011003e0008800801b202c400800d001d00ce4fa809880631204402402d807a1ff2015c00d00cd00a6006804a804f003401f400b801a002a00fc00d003d0096006807e8047003403a4021801a01ca00dc00d00bd0066006804e802f00341e040158342168400c87650975004e4fa80990ffe0d6c4008691134e1acc4f44011901620245f185d1125a2c5c03c80b8801b) (ReplayFast.packedGroup 2 0x4008001000600140148800800b00f43fe4003800600740028805014a2002002c7ff000a201c400802b0b26009400c83ff000d001640087fd0462164c0d3801e8007000c052880080071ffc001802d00022002001c807100a200c240800b002e000c00d8005015a2002002c3ff07fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000400a000000080009000000004000800088004000010100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000400a000000080009000000004000800088004000010100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000400a000000080009000000004000800088004000010100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 52, 74, 87, 91, 107, 122, 156, 159, 175, 205, 207, 218, 234] 0x4000400a000000080009000000004000800088004000010100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j12.mp hpred)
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
    exact (j2.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j4.mp hpred)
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
