import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1857032aa)) (leaf 0x17e2ec598ab)) (.fork (leaf 0x1b617c2d853) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da39452865)) (.fork (leaf 0x15623445883) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e635c69893)) (.fork (leaf 0xe21b43282d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1422744c821) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ae324638c3)) (.fork (leaf 0x1ca1b434865) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1c23746d89d)) (.fork (leaf 0x10a175) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x12620c09803)) (.fork (leaf 0x16e2d459833) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1021842e851) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x14224447889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c23646b8d5)) (.fork (leaf 0xee1d439833) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1d22a453889) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1da3346288d)) (.fork (leaf 0x1d21c434867) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x2023c4778ed)) (.fork (leaf 0x1be2844f81f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x2023846c8d1)) (.fork (leaf 0xfe1ec3983b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ee2e45b837) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 60 7 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2bd)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1d239c638a7)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xde19c2782f) (leaf 0x128820))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b234464889)) (.fork (leaf 0x1ce1bc33847) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ba2744681d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ee1dc33837) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xbe15c0f817)) (.fork (leaf 0x1722d452895) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a631461883)) (.fork (leaf 0xe619c31843) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1e61ec39833) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x4f01e)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1a233448851)) (.fork (leaf 0xf61bc3584b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1d639c718a3)) (.fork (leaf 0x1021fc3783f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xf61cc2d853)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(start h 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x18bf102ae)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1b616c2581b) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15a2744688b) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1ba3646a895)) (.fork (leaf 0xe21bc3584f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1f23dc738d7)) (.fork (leaf 0x14e29451883) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1101c7)) (.fork (leaf 0x1ca1d432845) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1b22644a889) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfe1dc39857) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xba1340e80d)) (.fork (leaf 0x1762dc59893) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1161bf)) (.fork (leaf 0xd619431843) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1a625449883) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c23646a859)) (.fork (leaf 0x1e61ec3b873) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x2023fc70881)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d21a432829) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ee3cc71873)) (.fork (leaf 0x17e27c4781f) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e63ac728e3)) (.fork (leaf 0x104a07) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xda19426845)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 62 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x17a2d45683d)) (.fork (leaf 0xbe16c2781f) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ee3bc73867)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1be35c698c7)) (.fork (leaf 0x1021c43786d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ca2d452825) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d63346588b)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x14227c4b88f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1141df)) (.fork (leaf 0x1021e42c839) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x14227c1081f)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1aa334628c3)) (.fork (leaf 0x103163) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1ae2644b893) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12d82a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x79072)) (.fork (leaf 0x1e22c4568a9) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b635469893)) (.fork (leaf 0xe21b43584d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x14227c4c821) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1da3a4728c5)) (.fork (leaf 0x18628c41803) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x2023f44087d)) (.fork (leaf 0x1822e45a839) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1887092ac)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1b616c2984b) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xda1942682d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ea3945a875)) (.fork (leaf 0x1822844e821) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ae31c61847)) (.fork (leaf 0x1ca1a432825) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1722644b889) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xf21dc39837) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1322240c809)) (.fork (leaf 0x1762d459833) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xe619c32863) (leaf 0x11a804))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1d239c728c9)) (.fork (leaf 0x1a224446889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61d439853) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d21a433849) (leaf 0x123896))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1be2fc4f897) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e639c728e3)) (.fork (leaf 0xf61cc3583b) (leaf 0x107607262))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xf61cc1d833)) (.fork (leaf 0x17e2dc4b837) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 61 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1822f45a8ad)) (.fork (leaf 0xc217c2b84f) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ee39c71867)) (.fork (leaf 0x13e2444788b) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be3646b897)) (.fork (leaf 0x1de1bc2782f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b6334658c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1da394668ad)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1021e43a859) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1c634c61883)) (.fork (leaf 0xe61ac31823) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1aa2d44e895) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1be36c6985b)) (.fork (leaf 0x1e61cc29833) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x5d03a)) (.fork (leaf 0x1da2b45288d) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ae35469893)) (.fork (leaf 0x1d61ec3584b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c22844f89d) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e63ac718c3)) (.fork (leaf 0x14622c41803) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xee1cc33863)) (.fork (leaf 0x1822e45b8a9) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2b5)) (leaf 0x1822f45d89d)) (.fork (leaf 0xc21742d81d) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1de3a473867)) (.fork (leaf 0x19a2744888d) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xde1ac3382f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1662ac51883) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1a232463889)) (.fork (leaf 0x1ce1dc33863) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba3544e85d)) (.fork (leaf 0xee1cc2b837) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2023045e8a1)) (.fork (leaf 0xe61ac33863) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d239c54869)) (.fork (leaf 0x16a2644a893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f23646a859)) (.fork (leaf 0x1e61dc39833) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x85)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1c234466891)) (.fork (leaf 0x1d61bc3686b) (leaf 0x124898))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1e638c69873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021f43683d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xa213c2684b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(start h 2 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x11318f) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1021c434831) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x10ea1b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ba334658c5)) (.fork (leaf 0xd219c32829) (leaf 0x122814))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1121ef)) (.fork (leaf 0x17e2844f88f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023846f8d9)) (.fork (leaf 0xfa1ec3983b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x2a43483905a0a814c21012) (leaf 0xde19c17827)) (.fork (leaf 0x17e2e45b837) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ca19431845) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d638c658ab)) (.fork (leaf 0x1ae27c4b893) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf21d439865) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x640a813024043084)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1b43582d) (leaf 0x12689c))) (.fork (.fork (leaf 0x107145) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1822844f821) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1d239452865)) (.fork (leaf 0x15226444809) (leaf 0x134838))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1da3345688d)) (.fork (leaf 0x1f22e45a839) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 45, 33, 57, 9, 105] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x15687c)) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19623c45883) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e636c69893)) (.fork (leaf 0xfa1b43284d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1c22844e891) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ca1d434865) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13225c4a889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf21dc39867) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x18620c21803)) (.fork (leaf 0x1762d459893) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1021842c821) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1a224447889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f23646b8d5)) (.fork (leaf 0xea1cc31833) (leaf 0x12a824))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023fc778df)) (.fork (leaf 0x1d22a452889) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1da3746684d)) (.fork (leaf 0xf21a433829) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x2023c4778d1)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x106605262))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17e2dc53897) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 61 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x63e)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xfa1742681d) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239c53867)) (.fork (leaf 0x10e18d) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d236464889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x106a0b) (leaf 0x130830))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xee15c1b817)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1a631c61883)) (.fork (leaf 0x1c61cc33863) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x10a139) (leaf 0x1d239464869)) (.fork (leaf 0x1aa2744c895) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1e61cc31853) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x5a034)) (.fork (leaf 0x1622b44682d) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d61ec35863) (leaf 0x12589a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14227c4e891) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e639c718c3)) (.fork (leaf 0x2022043c871) (leaf 0x1338b6))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xd219c32863)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(finish h)⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(bitC h 27 0 4 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x18ff1862e)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1de3a4738c7)) (.fork (leaf 0x19a2b44688b) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ea3646a895)) (.fork (leaf 0xe21bc2782f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1c629451883) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1151c7)) (.fork (leaf 0x1ca19422825) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1b22844c889) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ba3546689d)) (.fork (leaf 0xee1cc33857) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xda1341680d)) (.fork (leaf 0x1e62dc598a3) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x2023045f8bd)) (.fork (leaf 0xe619431843) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b235464859)) (.fork (leaf 0xee1cc31833) (leaf 0x12b826))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x2023f460881)) (.fork (leaf 0x1d62b45588b) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1e2344668c9)) (.fork (leaf 0x104169) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d6394718a3)) (.fork (leaf 0x1021f43a86d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xde19c27847)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 63 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17a2d44e83d)) (.fork (leaf 0xbe15c2781f) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1de39c53867)) (.fork (leaf 0x10d18f) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1be35c63897)) (.fork (leaf 0x1021c437831) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023e4748d9)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d636c6588b)) (.fork (leaf 0xf21a433865) (leaf 0xced96242))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1be2844f897) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1181df)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x15a29416825)) (.fork (leaf 0x17e2e45b897) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ca354628c3)) (.fork (leaf 0xd219431825) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xde14427847) (leaf 0x610a212422843084)) (.fork (leaf 0x3603c0588ae1582a048030) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e6354698c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1c22844f891) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1da3a472865)) (.fork (leaf 0x15224444809) (leaf 0x10e615266))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1722d454839) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 88 [87, 86, 84, 72, 120, 24] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x15787e)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1b616c2981b) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x15a2444688b) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1aa34c62895)) (.fork (leaf 0xfa1b42682d) (leaf 0x12781e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x340380600a113826048020) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1ca1d436865) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1422644a889) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ba36c6689d)) (.fork (leaf 0xf21dc2b837) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x19222424809)) (.fork (leaf 0x1e62d459893) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1101bf)) (.fork (leaf 0xce19431823) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d239c72869)) (.fork (leaf 0x1a228448889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c23646a8c9)) (.fork (leaf 0xf61dc39863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xda13425845) (leaf 0x2023fc7e881)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf21a432849) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ce394718a3)) (.fork (leaf 0xf61ac2d83b) (leaf 0x132834))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x16e29c4b837) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x17a2d45689d)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235c63857)) (.fork (leaf 0x108a0f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1141f7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d636c668cb)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x121892))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1da3945686d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1021e434859) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xf616c1d81b)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1aa324628c3)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1da3ac718cb)) (.fork (leaf 0x13e2644b893) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1b634c6585b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x6704e)) (.fork (leaf 0x1da2b44682d) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1b6354698c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1822844f899) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1e63ac71863)) (.fork (leaf 0x14624c41803) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x2023c440871)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2b9)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xba16c2681d) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x15a2744680d) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xde1ac2782f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1a232462889)) (.fork (leaf 0x1ce19c31827) (leaf 0x120810))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ba2844e81d) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xee19c2b837) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x13a2540e815)) (.fork (leaf 0x1722d4598a5) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x18e31461883)) (.fork (leaf 0xd619c31823) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e23a472869)) (.fork (leaf 0x16a2744a893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1e61ec39863) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x87)) (.fork (leaf 0x17a2b4558a5) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1e234466891)) (.fork (leaf 0x1d61ec3686b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xbe16c2784b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(start h 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1be17c2781f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x11718f) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee35c63857)) (.fork (leaf 0xee1d439863) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023f46e8bd)) (.fork (leaf 0x15229c52889) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1da3346584d)) (.fork (leaf 0xe21a433849) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x114a27)) (.fork (leaf 0x1be2fc5089f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023846f8a1)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1318b2))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x620bc1682b)) (.fork (leaf 0x1ee2e45b897) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1ca354668c5)) (.fork (leaf 0xea1b434865) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1d638c5586b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1c23746d8d5)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2d459893) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1b635c69893)) (.fork (leaf 0x1da1b43584d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x10c145) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1822844e899) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1da394628a5)) (.fork (leaf 0x1922a444809) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2ec5983b) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x185703604)) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1b617c2d84b) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ca31452865)) (.fork (leaf 0x15623c45883) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e636c698c3)) (.fork (leaf 0xe21b42682d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1822844e891) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ce324638c3)) (.fork (leaf 0xea1a432825) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x110197) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x10c175) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x14620c11803)) (.fork (leaf 0x1762d4598a3) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1021842c851) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16224447889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61dc3a873) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1722a452889) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x19a3144684d)) (.fork (leaf 0xf21a433849) (leaf 0xd259d338))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x2023c4778e9)) (.fork (leaf 0x17e27c4b88f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2023846c8a1)) (.fork (leaf 0xfe1ec3585b) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x1622b41882d)) (.fork (leaf 0x1ee2dc59837) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 60 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2bf)) (leaf 0x17a2ec5689d)) (.fork (leaf 0xc21742681d) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1d239c63867)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d234464889)) (.fork (leaf 0x1ce19c23827) (leaf 0xca58d240))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xe214426811) (leaf 0x13e25c0f817)) (.fork (leaf 0x17a2d452895) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x19631c61883)) (.fork (leaf 0xe619c31823) (leaf 0xba56d236))) (.fork (.fork (leaf 0x104139) (leaf 0x1f23a472869)) (.fork (leaf 0x16a2744c895) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1be3746d85b)) (.fork (leaf 0xe618c29833) (leaf 0x12c828))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x5702e)) (.fork (leaf 0x17a2c4568a5) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14227c4e899) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1d639c71863)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x133836))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x20238440861)) (.fork (leaf 0x1722dc5a899) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(start h 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x18c7112ae)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x19a2744688b) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b235462895)) (.fork (leaf 0xe21bc3382f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1f23dc738b7)) (.fork (leaf 0x15629451883) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1111c7)) (.fork (leaf 0x1ca1d432825) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1722844c889) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1dc39837) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x13a2340e80d)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x118a2f)) (.fork (leaf 0xd619431823) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1a625c49883) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1f23646a8c9)) (.fork (leaf 0xee1cc31853) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xda14426845) (leaf 0x2023fc60881)) (.fork (leaf 0x1762b45582b) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1c2344668c9)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1be27c4781f) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d6394718c3)) (.fork (leaf 0x1021f43d83d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xbe15c27847)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 62 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1de39c638a7)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ae34c63897)) (.fork (leaf 0x1021c437851) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023e47a8d9)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d636c658c3)) (.fork (leaf 0xe21a433865) (leaf 0xce595242))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x17e2844f897) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x116a2b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xda19416825)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ca334628c3)) (.fork (leaf 0x10c163) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1da3ac5586b)) (.fork (leaf 0x16e27c4c897) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x2102202402803004)) (.fork (leaf 0x1622b448831) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b635469853)) (.fork (leaf 0xfa1b435865) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1822844f891) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1da3a4728a5)) (.fork (leaf 0x13224444809) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x2023fc4087f)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x188f0a2ac)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1b61ec2d853) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13a2444688b) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba354698c5)) (.fork (leaf 0x1da1b43284d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ea3545a875)) (.fork (leaf 0x1c22844e821) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0xea1b432845) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b22644b889) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf21dc33857) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x15222414809)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xce19431843) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1d239c728a9)) (.fork (leaf 0x16228448889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e61d439833) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1762b4558a3) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d21a433829) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee3d479873)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1ce394718c3)) (.fork (leaf 0xf61cc2d83b) (leaf 0x10760740c))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ee2dc53897) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 61 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1822f45a89d)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ce38c53867)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be3646b857)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x112a23)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d6334658c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0x121812))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1da3946686d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021e43a839) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1c61cc35863) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1aa2d44a815) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be36c6585b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x6604c)) (.fork (leaf 0x15a2944682d) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ae35469853)) (.fork (leaf 0x1d61ec3582b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f23d4798e5)) (.fork (leaf 0x14227c4e821) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1e63ac718a3)) (.fork (leaf 0x18622c41803) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xf61cc35863)) (.fork (leaf 0x1822e45b899) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2b7)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xfa1742d84d) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1d232463889)) (.fork (leaf 0x1ce19c31847) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3746689d)) (.fork (leaf 0xfe1dc2b837) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xde13c1780f)) (.fork (leaf 0x1e62ec59893) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xd619c31843) (leaf 0xb8569236))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1aa2644a893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b23544c859)) (.fork (leaf 0xf61cc31853) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x7)) (.fork (leaf 0x1d62ec5582b) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1c234466851)) (.fork (leaf 0x1d61b435863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1e638c59873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e6394718a3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xda1ac2684b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(start h 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1822fc5d89f)) (.fork (leaf 0xfe17c2781f) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x11518f) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x110a1f)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x19a32c6288d)) (.fork (leaf 0x1d21a433865) (leaf 0x122894))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1131ef)) (.fork (leaf 0x1be2844f88f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2023846f8d1)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x131832))) (.fork (.fork (leaf 0x103153) (leaf 0xee19c1b827)) (.fork (leaf 0x1722dc53897) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ca19431825) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1d439865) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xda1ac2682d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x109145) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c22844f821) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea3b472865)) (.fork (leaf 0x19226444809) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x17a2d44e895)) (.fork (leaf 0x17e2f45d83b) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1568fc)) (leaf 0x1762cc5583b)) (.fork (leaf 0x1b617c2d81b) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1962ac45883) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b2354698c5)) (.fork (leaf 0xfa1b43282d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14227448821) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ce35c638c3)) (.fork (leaf 0xd219422825) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1422644b889) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf21dc39857) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x12222408809)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xd619c32863) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f23a4738e5)) (.fork (leaf 0x14224446889) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61d439863) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023fc778bf)) (.fork (leaf 0x1d22e454889) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d21e434867) (leaf 0x123816))) (.fork (.fork (leaf 0x10b13f) (leaf 0x2023c4748d1)) (.fork (leaf 0x13e25c4781f) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1d639c728e3)) (.fork (leaf 0xf61cc3585b) (leaf 0x106e06262))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 61 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xc217c2d857) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ee39c718c7)) (.fork (leaf 0x10f18d) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be3646b8c7)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1021e43a869) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x4207c0e81b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a632c61883)) (.fork (leaf 0xe61ac31843) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1d239454869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1be36c698cb)) (.fork (leaf 0x1e61cc31833) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x5b036)) (.fork (leaf 0x17a2b45288d) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d61ac3184b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1822844f89d) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1e639c718a3)) (.fork (leaf 0x12622c41803) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xea1cc32863)) (.fork (leaf 0x1722dc5a839) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2b3)) (leaf 0x1822f45d8ad)) (.fork (leaf 0xc21742d84d) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1de3a4738a7)) (.fork (leaf 0x15a2744888d) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ba35462895)) (.fork (leaf 0xde1ac3384f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15629c51883) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x19231c62889)) (.fork (leaf 0x1ce1bc33863) (leaf 0xc758730c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1b22e44c889) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba3546685d)) (.fork (leaf 0xee1cc33837) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e62dc59893) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2023045f8a1)) (.fork (leaf 0xe619431823) (leaf 0x11b806))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1d239c64869)) (.fork (leaf 0x13a2644a893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23646a899)) (.fork (leaf 0x1e61dc39863) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x5)) (.fork (leaf 0x1d62ec558a3) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x10611b) (leaf 0x1a233464851)) (.fork (leaf 0x107169) (leaf 0x124818))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d639471863)) (.fork (leaf 0x1021f43a85d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xee19c2b847)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(start h 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 2 (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1be17c2b84f) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x11018f) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1be35c63857)) (.fork (leaf 0x1021c436851) (leaf 0x129822))) (.fork (.fork (leaf 0xd613425843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d636c6584b)) (.fork (leaf 0xd219c32849) (leaf 0xcf597242))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x14227c4b81f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023846f8dd)) (.fork (leaf 0xfa1ec3985b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ca1b432863) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1de3ac6586b)) (.fork (leaf 0x16e27c4b893) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x2402803004003004)) (.fork (leaf 0x10e1b1) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1e635469893)) (.fork (leaf 0xda1ac3282d) (leaf 0x12681c))) (.fork (.fork (leaf 0x102145) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14227c48821) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1d239462865)) (.fork (leaf 0x19224444809) (leaf 0x10e615428))) (.fork (.fork (leaf 0x109159) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722d44c839) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1578fe)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19a2444688b) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1da1b42682d) (leaf 0x12789e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x10e1a1) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x10d1c7)) (.fork (leaf 0xea19422825) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1722644a889) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfe1dc39867) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762dc598a3) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1141bf)) (.fork (leaf 0xe61ac32863) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23a4738c9)) (.fork (leaf 0x12e25449883) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1c23646a899)) (.fork (leaf 0xf61dc39853) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x2023fc78881)) (.fork (leaf 0x1762b45588b) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d21a432849) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ce39471863)) (.fork (leaf 0x102a03) (leaf 0x1328b4))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x20230440841)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 62 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee3646b857)) (.fork (leaf 0x10c16f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b63346588b)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xcd593242))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1101df)) (.fork (leaf 0x1021e434839) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1422741081d)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ca324628c3)) (.fork (leaf 0x101163) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1da3ac658ab)) (.fork (leaf 0x16e2644b893) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x73066)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe21b435865) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1c22844f899) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ca38c62865)) (.fork (leaf 0x18624c41803) (leaf 0x10d613424))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x2023e440879)) (.fork (leaf 0x1822e45a8a9) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2bb)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xfa1742d81d) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee3a473867)) (.fork (leaf 0x19a2744680d) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x16a2a4528a3) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b232462889)) (.fork (leaf 0x1ce1dc37867) (leaf 0x120890))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1ee1dc33857) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17a2e45a895) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x19631461883)) (.fork (leaf 0x1c61ac33863) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1aa2744a893) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x10e1d9)) (.fork (leaf 0x1e61ec39853) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x4e01c)) (.fork (leaf 0x15a2ac5288d) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1e234466851)) (.fork (leaf 0x1d61bc35863) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1d639c718c3)) (.fork (leaf 0x1021fc3b86f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xee1cc2b853)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(start h 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x10aa13) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x12223c46889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xee1d439853) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1722a453889) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ba3346284d)) (.fork (leaf 0xe21a433829) (leaf 0xd159b244))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1161ef)) (.fork (leaf 0x17e2844f81f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023846e8a1)) (.fork (leaf 0xfe1ec3985b) (leaf 0x105603262))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1722dc4b837) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1ca35462845)) (.fork (leaf 0xda1a432845) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1d632c5586b)) (.fork (leaf 0x16e27c4b817) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1c23746d8cd)) (.fork (leaf 0x108175) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x11620c05803)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21b43284d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1c22844e899) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da39462865)) (.fork (leaf 0x11e23445883) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1ea3545a895)) (.fork (leaf 0x17a2ec5583b) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5360a6816503850d4e0a781c2869b2d7c411831e851b0a345b4428985122da2195c4ab17ae12b2194c90303550c9e4568a84864b0e3c5b6432383da16ca149c29316d10c862b78b70863f2d7c4c686a4863b0ccc196819c86372bec56f431983961c8c3a6871a862f0a4c5e4828c862b07dc5b14313905220bc5be430393ca279c0d54301889215da17ec6a916bd0bee4ce89a316f90bce4a182f285f326144be8b7c85ef0ecc1da819c85eb05e448f82f3928e070a175c6ad16bd0b9e093812903810b962cc856a85c7239447481aa85c315ac16fc3af075a06720bcc91b02f2247a16ec8e312e90b6e1ca839b03810b6680a9024848f091c72e42d7848e396a16ac2471cb10b4e1238e5685a3091c72a420b841635ba167c20b1ad90b361058d6a8597082c6b442c98416359a10cc2191ac10b1e10c8d5e858b08646ae42c18432356a15dc2191ab1088e1118d428573088c6a042b5844634fa156c2231a790a661118d3a8503002c699423d847a338213bc23d19bd09ce11e8cdc84d708f466d4217842e3302116c22d196109a61168cae845f08bc6514211845e3282106cc93041a08446424267841a3202132cb5d1119098e5ae888a84c32d74319425f96ba18c212ecb5d0c5d096e5ac862284b32d6431042578126095621a811884a70ea40ce425196da145c127c311070d09360e4866111e21952125ce6f1ce209261898b6c848f39440008e52848b1f7c3f087e30fca070c46c88dd16f9090e0f98b6284832d8c0298b6c846327a44f581aa844734dc0e58d38843335546ab817f96c605fc39d8b6e842735145da8d46841f35c46b981bb16c5082e6b181dd1ac907c66918d2119ee2ebc67c400b99ca002c119823d1a3a07c46688ce119e2002c11e82171a3a07c468f8d051a0e33dc67c8ced19be090466741f19a1e331c5d18cc88017090c122823d19c608cc66a8231198a08b465b82230416083c109821903e2002c8119021188d002e0058c5483e307c46314219843231b2109c21318f5083e1078c8a8417082c64d4223844632a2122cce519e9090e11e8233042e34246858cf719f233946788ce119a609066608cb9173a32ea106c20d18de0714638420d841a31ca11eccd7039a3362119c2170462330a10bc233047a085c108820d192a325c6478c83190a31fc639810f18e108f61178ca4846708b46594231846208bc1118ca6846308b465a422f993a000c64f422d9956072465642238416085c64c420b841e082c644420f8426083c63c42138432084c63542198432088c810901f1889088e0058c52843307c4630421784160844643420b841e082c63b420f8426083c63442138426085c80f901d1885085e0058c50842707c462f42118416083463a420b841e082c633420f841e084480e901b188108460058c4e841f07c462e420d84163194106820f2032405c61e420f8016312a106c1f118b1082e105820d2036406461f420d80163132105cc5b03e32d6c62b400b96ae3122004c00917e6002a0f7c00917e2002a0f6c00917de002a0f5c00917da002a0f4c00917c6002a003c009179e002a002c005171a001a0eec0051716001a0e6c0051712001a001c005170e001a000c001170a000a0e5c0011706000a0e4c0011702000a0e2c00116fe000a0e1cb5d16b22de20e0cb5b16ae2dda0d5cb5916ba2dd20cecb5716b62dca0cdcb49001506665a2800a832f2d0c0054195966a002a0c9cb3100150646563800a831f2b14005418d9586002a0c5cac1001506264e0800a830f26f400541859376002a0c1c9b900150606451800682fb22840034179913e001a0b7c89b000d05b644c800682d31d1c00341678e8a001a0b2c743000d058e3a0800682bf1c6400141598e2e000a0aac7130005054e388800282a31a5c003414f8d2a001a0a6c693000d052e348800682931a3c00341478d16001a0a2c687000d050e326800682831924003413f8c8e001a09ec645000d04ee32180068273190400341378c7e001a08bc6070005045630280028227180c00141118c02000a087c5ff0005043600385fd0009042e00385fb000903f600385f9000903ee00385f7000903e600385f5000903d600385f3000903c600185f1000103be00185ef000103ae00185ed000103a600185eb0001039e00185e90001039600185e7000103862f0800881bf177c00440dd8bba002206dc53300110366220800881af0ca400240d5864a0012059c321000902c618f8004815f0c6c00240ad86320012055c317000902a61728000814f0b8400040a585b20002051c2d7000102861658008813f0664002409d832a001204dc191000902660c78004812f062c002408383120012040c155000101fe0a9800080fb0544000407b829e000203ac14d000101ce0a5800080e3051c000406f815e0012036c0ab000901ae053800480d30294002406581460012031c0a10009018604f800480bf01d4000405d80e2000202dc06f00010166035800080af01a4000403b80ca0012016c063000900ae02d8004805300b4000402780560002012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1b6036806107b517ce031806f07b517c61f08ba107b517be5af86a717fa0baa147cb6905162f04147457596ca1ebc5ff87ac8adf2dc42ba8bc90add0f1e1e381208ae715cc5b8456b8ad62dc22f6c57516e112962528b6e8bd71eac5b245e98f522d922f3c7af16c9001e003885a8bcb000443545e394822dba2f0ca3b16dd07b60f68b368bbf001445345dd946e2dba2edca3f16dd17660f785da820b04145af45d78d4a2d7a2eac6a716bd174e4078b688ba3202c5b445cf839a1a62174c00105d117164678b6a8b8723345b545bb8396055a2d9c1dd0e9101de0e48076821304245af410182022d7a081c10316bd041e0838b5e86c70d8c5b545b1838a00ba0fcc1f916c50d861b08b6a894f129c5b744af895e2dba256c4ad16dd12ae2558b6e83eb07d45b140678006019a2d7c1cb0e350e261c48b6c86d70dac5b5436986d22daa1b2c36516d516b64638b6a8b5723245b545a983de2cfa1c8c39116d90e1e1c38b6c8b4f2b945b8400980122d2a2d2cadd16e1168e4088b688b431e9c5b2459b95ce2dc22cbcae316e1163e56f8b708adb15b45b8458d851e2da2148c29116d10c5e18b8b688b17072432a4585901a2da223ac80916d10ad600485e284e72aa423a8a06845f0ad41398d2b1a4634842c282731a5607c46908d231a5a1bac6878d1319fa3394117458596be04ba139c2730b0a162c1398ce5045e33fc673826b098e137c13482110a16099c63e8b9318fd162e1398cf919fa3394117458599ee33f4672822e8b070d041a3819c89372dc458d8793093516065b7859d16de05ec23e457f819a03240ce457d96be207433482fc8aef25bc61289748ae32d8c0b8820103f9114e229819c8ad3253c4ab8b7c87172db41c3838b060a159e01681c08acb2a246138a808a17142c64844e189c23fa22b1c4e11fcd09ce1398d1889bf137c65e44c7898e332a2b0cb6b007a00ec1b2455f91962daa2aecb650fc61eaa210c41d08422dac43e89228ab33f0c55a8fc48aaf3b0c1ce8ec48aa70734333895b0d3115466fc87e71bf5153e78989491e2910e616184390daa046a2a5cb6b06c602c41b24549916e0d0c4b845479c6e0b0c71a45459c0e37e46fd8bca86cf0d9c5b540ff96be04045d380fe8a8726244c18b6b06620d8a2a0c311095d14fe5b5836b17220d9a29ec0cf0b960a520fdc1fb16c514ee1618b630a42014c121453982ee2d8a29bcaf515de2df229ac94512822df2299cb5f02122e4408245318a3a0694276452f916214b630a88c88a572ce431242c385862d8a28fcb6905360a2a28dc22b045206721c6c38d16d9144e3ab8759035512a62548b6e88fb148423e4281838a1822119cb650f5e302c3d542238e4e1e9a040c0810152067210cc7370fc21f5210bc8f111da06aa109c11d1742048a105c973185625ba005c2130a26082c10c822d1aa6088c0058ce5042e33b414081f11a01002e14081f10466341468d800b1a69144e1078d7c8427363c6c68513042635fa289c22d1a9e0b1c16782b9841e35ea116c2b90a2609cc68d822d0466341a289cd3104e6345c6878d2f1a462ec46904273845a340c672822f841a33a2116c20d042e33ba106c2730a26146c116822f0a16083228dc4df197d144e2638ccc8a172db45b18c8f00aa3232282ce43000e391227fce7d000a39fa278ce8b116e3a32275cf4d076e3d3a272c4e51f762aac7dc44e596d63ee42878fba89c33f9423a8fe284ef40140f79006847b4034004900e8467085c679823d098e08cc668421784ee138426f821689c3131c66744df99722d943358cba841f35c41078b690eb635ca26bcb6515f2135639787a689a705cc10081fa899b2d8c10280470629131e6638095199107de6908d230e0e1c040e141f396d622bc4c686131191025e5b181f3012e07da260c001066a0bbc17444bf96ca1cbc5b28af910621eb225ec7ad16c912ee47b865f0ca912d64d988948967282c6108a0c893b1e945b2408b8116070224dcb7115ba30b45724253874a094a24cc57116e102be1eb80af07b9120e120825516d911f618884a488ef274c4ea81aa88eb2c245b244738dca070a238c6ab16bd11be25b84b9038102f605e80c1033911b62348467033911ae5b683b70721117e46b88e10385117648f8c211241116e16d8364888b1c0c3828b7c8887292c5238a451492070c37e86ff16f911067ce8a4d1f3d10fe4aa895b038510f64eb8a8088772da415b81a1062d10de5b78309096e10be2578bb90951109e5b18b6d077a14741bf838703e602b4205c09703810ca6482832888032da43a5879910150ff645481aa87f3240c454897087ef208c40543f5976e07e21f8ca4f14a62df21f4c9e113be06aa1f1c38b16d90f466d58dc085170a2c5b443cf96c607f45dc8314879b14841c643cb8e4a1c6a0f5cfcd03d63f3a1e4cb6905620d621e3cb9f02390f167738efa83d33d6c0f48f5c87773fbc1dd43c3856e04721e0c4590ad50efe4078b68877b2db428e838a86ef0ddc7fc43bb86ee3fda1dcca47148a2df21dbc43716d90eae58a8b0d16f90ea645688c8874728f45b7438f8fc21f6a1c2c72b03850dfe5b1851d06290dee7ce84bb1f3d0dde7f981ed1fe90dce3cd879903550c0e1818adc86bf1e5c3ca81aa86bb1a945af435b8ea22a221accb6904420a220fec1fd16c5) (ReplayFast.packedGroup 6 0x1d8e7ca8fa48ec33f0c2928fc48ebf187427583770ac60ae41dd82ce8ebb2da414d843a8ea71f8c0e1474f868a0cfc28d471b8cc2162a2afc6671249050e5af8b6b0c32157c38d814317f611c23a5c65d0b15059e5038167141d16365b48289177e16323a4c60f05011d1e0b481630fb11d165b58a970e8721f43a0c5ab0282171239fc6190dca11c239eca97138e08da39dc4f70a611cce43e8b0712351cc65b5861b155216aa288c51109d91cae5af89950c361c82392c6e502991c865af8669105a175a139c87d0e5e09ca38ec6670cfd1c6e0a181410ba91c662d08149097908ee5af86e30cc60bf211bc4530dbd030e11b823b048502fe05f80c303391c5e5b584fb007e0d8a38ac7370fb11c4e11086ac8e232a44545470f83a62ecc0ec470d8a961a440e9470788ea303c2e947058c260a02381cb5f0886114c30b85ee8dff10b405d84148dfb1d3c3a581aa8df71134225819c8df327b45b8846588ca278c5b746f786ca2f441b446f58cc22c1c33f46f3960e21f450443cb8e960f2a33fc87d0cfd1bc65af86650dc60bf21c7c737071d1b7e5078a0d10f21b7639681c28db725fc4c583b88db31cb42f446d7939627340d546d390e61792368c81b0d931d4440946c78ce61f8c359c7db181a1f5a356c0c50d19114e5248a4b03850fd65b183f50629114622884528d5700cc06181a30b611aa618782e88d4f05840eb407580ea01cc2b546a5902620fa351cb710b3215ac350c227044a067234fc2c3056211d234ec83b102a174a34dc1a1034e11d234cc29b054a174a34bc2ef033a057422b82250d2b05d42dd446388c611840ce4693839e2ef40e84691840208140e0468f819e10b420a468d85620a6c0d08294885f10bc5b7468b807a08140ea468996e22bdc4e8858e8d0f00d40de85b08d0b0d241a5819c8d0726244c1898716d62d7c27d803f06c91a067918f071dd63bca33fc98312350b567b78f4305a919c678c8f2c8c2b3bbc784460d9dde3c0a305cec91dbd092e1258eb28c133a7c75945059d3e3ae2278c50509e1181e6ff8e148c0b37fc70d42c9859237a2301cdd31bd118066e98dee85770aec6e0402f805e36722a3cd831b3913fe0178d9685a3360c6cb42c5858a185478d42c5858a183478242c5858a182c77842c584d61824770426b84d6151c765426b849613fc75a424b849609ac16282d11ccd092e1258ea084d717fc13586071c5917fe2ff86051c2d17fe28586031c01142e16486011bd50b2616485ff1ba90b2615d850b1b850aee10782c91b59083e01782bb1b3100be14c820f1b090036007800d038a013c18e802e8c730edc4d641ef905e07bc4c98aaf160a2cfa31bcabd0c71188e595889289cb2cec44844e1967618da16ccb3912bd0836106862284cf0834689826709ca34a214cc20d05320b6468a41eb83d6138230ec61d09c119b67cd8faa8cb73e647d546579f363ea232acf991f51194e7bb8f888ca33ddc7c3464f9e72131a326cf111e4d192e7878f268c933c4479246479e1e3c92322cee71df9190e75f8ed48c833b0476a463f9d823b5a31ec2d31d55091e71082468c77388c12346339bee382a318cdf51c1518be6fb8e0c8c5b37246ef462b9b963782005c00b1b7118960058db68c47344c14c420d8c460834675462399ce33fa11ecffd04790b3e7fd823c858f3ff480042b99ff64002116c22d1b4109a61168d9e801708b40058da2845f09a46c3422d8c460ae416782c7045e08b46a8462384d2362a310c2691b1108f67ff823c86ef3fc41bb44e19fbe13822b1cfdb0ac507ae7db81ea8c3b3ed40f544df9f66137a275cfb109bd131e7a584c685af3d2416b41e99e8e07a42758f5483d307a47b146159e021836776860b9dba182676385479d6213fe1258e9c85a739b416942cd9cd60b32165ce69059513c673282c484970b4427884ff1cc6092c73944ff89fe3a02278c4f11d1d091e7198246858338c416042ad9c5e0ab2282ce2b04d50b4630382d10a0a38a42a38e388a0b141472346079c2618166fe86039bce18066e885ff9b7e142e6d482c99b2a0aee1078d808533349c133420f89ca083c16482bb1a92349414c420f841e35d2272cd1105b3339c67d421198fe084213bcc7d042108f616c823d04ee402a11ec23d20250b6616c84e504ee4022272c23d202107ae0f58fcb09ca3f020f5c1eb1fa9137e26f8fc909ca3efa26fc1eb1fa5131e26384eb1eb1131e0f48f6685af0b5c2758f5685af07a47b242d585aa13ac7a942d583d23d82169c2d305aa092c73d42d589fe3a22169c4f11d2d0b3616682d3049639e2169c4ff1d0d0b362788e9485970b2c166824b1ced0b3627f8e84859713c474942c5858a0b2c1258e74859713fc74142c589e23a42123c247058a151c72042c58a0a393a160c2d70582151c71f42c18a0a3932156c2d5055a151c71e42ad8a0a392a135c2d304d6151c71d426b8a0a3922134c269059a08bc6a682c484d3083c6bc426784ce0b2c16082ad1a95099e1078d76842309ac26384df04d20844133850a8bfb1cc45b245fb9e7e262479e42e196e2165417045418392196c32a452396de16542a044bb9512148c5b64445839212ea1e5c1cb0795110e5228a47088a110a0abc1cb036605dc0ab45f9839219521d8cb7107620b922fbc3dd17ae0f7a2fac7850499))) (q (ReplayFast.packedGroup 6 0x174c161883f16c6014c08d49af80a62d8a2b9cb710ada2f7c2b9494196c606e44a049ad8eae278454049a983b22e540eb49a1825e1c045af499b96162d9247cc8f9035622cc4b7474b8efa19ec3a5480b901633940f88d0f112e02e467b829890172d7c67c8ce51015197632e877d0a7504160828b5e93330b8c38d4997982612724c9c0d5038126466f185511bda380a4c7cb5f19f2202a269c4d316c526064c18b6a91fb2bec41348f991f223f40d54977916623e44b8453b91fa19ec2c545398a7214ea2a2ce090a8a378c6f643f9930623bc43c83f9035525ae5b6838d17a60f8a437c8ef10dd258e0ce80bd0b61257e4778957930e25c2181c77f0605254614d81d2929f023c03b494b816a02dc0ce45618a9615840e04949917a3e0a4a2c3110be1250628e8242927b207c55285a8926719940e144c9899229345b7493182322e9c08d492f8bfa2812494cb1d15d10f6e1ee8bd307b51f7644387dc921703a4072890b16d1249e21a8b6c922f014c1de48cd96c6233448acb6d16c6012c28e83e300760dfa489c81d0cd2175a488c4fb11bd243e3ae80030381242e40d86fd0ba1241e3c38afb15d124065048c09141d23fe3c98b1b15d123ae4ad845311c3000c1f681c091bf00fc0e8445b96d60cc422d48dd82ee129246cc8870bc9235e5b181f9172e07ea467c98d12e1233602984268da722a436946df952e1b7a383cb6905861e4c38344d789ae2d921a6cb5f0c360d32465c5fd03a9208640d882103a5135e3c384d68a23047403181188a072dac01f850306c513be2e2874102fa070a035c10100d6040a10dc4ef0a2108566d28da7042a086c0e044738dc611ca464c1d10136074a463c98d12e52316095812d16f5209606b81c080ab01545b6430396e22c6c181480b853221423b0cb6302e608040fc41dd83ba070a2fdc825123909de13b85fb0ec23b4c7728ecd101508be2ac8d9316c635fc3fa822f1b3636ba3b2c2770bf61d843b2475f84ee1d7a327c5fb0c9d0b563b085fb05a907a62fd81e88c43156431044f18f5213c2165c7a905950b363d482cc8c7b1ea431e42698ab209a2461c559045d00be1088559005d08b62ac822c849708442ac87a904950b262ac82110591142e2ac82110a1509ae10885590f5209ac76f44ff8422156427f45ff8ab208442ff42bb8ab2084415d420f8ab2084410742998ab2084414c41f18ab208440f8462d801618b2315c00b0c55187613b861c83d709dc0f544df84ee137a275c27709d5194e3b086528ca31d8432842d78bf60b5a263c5fb1e76131a45fc7611ee522f63b08f74917706cc0db819c91732a3c54a8b7c914f0edc4d28b6d114b0c441eb48a396ca1de4450c7e30465041e14d81af03a104160838b8f0209227e47a88f70355227644d80b30381209e4c3882691370f9c1f78b7a8cd719ac5b24899866a0cec0ce48979a461bac690489585620a42449c2110ab2364c15d4891930e25c2446c989083a25da445c39707322dea444c2db060e0e4243cc8af10df260c4b8486d9d5e2db47688ed310d7155c75b8e991d4521a67668ecf0aae3a64304486386ee158c1dd886290cf172c23a47818f022d92265ca4d09962dba432c3b7070d1ff628e8529115a189654b8a8a80171564312800b0fea3642005c26900151d867b486f91ed515666a285fd1a8d09de2ac8b6f0ec22d8a108c86504221ff45af861f04ed21965b5827700860842431d0030479218633b858a90bf018c030810490bb02e40d6884a90b706bc28bc51709d921660d6884490af199c4ad891888fb11f45b7475d94ce29940e146a7837206ec54145f384021a9a1e6cb6901721d72084cb6d06220f32036c06d0be6042242acb1b13ba2ba2429c3b7134a0f82292c5250a322a2a428cd23025e3482377c6ef0bb5213e5b588790b8a0604502484d862210ac1f0431983560fa439c83188f5b2dac4c187ac9097013c422484993a22ba2422c0330b611b7e5b581c30dbe21e40c085c4907b2dc458e8596906f2d7c37286190e7e17565fd85d490631b9c3748b7c8e7f1cfc5af482990fe209e334891a904b2ff44914819897a2fec36c48178a3213b22e1cb6b0b86171430f8aab03a1204633b85f88db32d943f086d8897b2d943f0872d0979203e5b4883503420a320b2c5a102ca17aa406c30d05d1021601b85b080f3021403c46ef82de1772376c6ef0dda2df2405cee30ecb3be478587648f4b1e942e24807873e0702402c86d0bc9099e6c982d0841b2d942f48c070bd507c610681f104cd200e020861b02011ff613b804104211fee76687f99d463ada3fbcf9d14ce3e7a3facda50412369a3f8cf1307e63c523f6c1c10d2200e438744a996de12a45ea84ac8fd73dfc7c847e985720b3a3f3cdcf1bad1f7612483e0887f3c4c21f8f148fa32a7c54147cb96ca1ca441484bc8297248c0a5891a8f7321f454b81668f5f21c42f247ad90fe1d0210fc345067e067210ec21d043e0672391c72303551eae5b4829b03420a323d4ce5f10fe39823b2c64d0d02193c79a865105ae1d923bbc7df0eed1e663cc8b6e8f4b2fe42e147a38e5a292c50247158fc21c523cfc66103551e6e335866902011e66187842e8f2b0adc08c47778fca2df23bacf0b1e4101e603c80768ee72da415b81b905111dae02886aa8ecb19547ba875f1f06) (q (ReplayFast.packedGroup 6 0xfc5a44b4f93ba126a5a6cb7115f228ca5a5cbd906c10f661db89a507b12d260ae8b478a1207425a2ca9713a22a0a5a1c83f0da31de4368443380de00b44c942b588660ad204ec09f013a07625a0c87d15c92cfe5b888ef146d2cf659e8b6f1fd62c9c7f64b3d9fd6167c7f6462b965a371c31545459be6151259dcb3505d5245e48b8b6c8f432dc44ee85a685d70bf45fb82ea829b1e842be85d7027e053259cc5cb0ba12cde0d38b628e4718443914b358b4205342f54b3382ba1a52598c8e3130e247a597c87715e12cb66dd87811b792cae5b883a716531664573cb7115ce15aa099c13302352c3e4eb84eb122a1d8a287c50f161d2c7e4b6896512452c564a48f94961f1424586ca49141d2c2e30384f085ab183416a43df87be2e941f04b0996d20acc067858c841f33946878851041d2c065b6843500a62db428e8331070d0a666728299131d2b466ec8ded15a12bf64c18af5842e25c2579c8351d752bc64ca8669123122ae45588b103552bbe0ce8aed81220f5a575ca97141d2b9e5f38498923b1e0c3c281aa912f2464615891c85330a640f888971a1d2b964c1892291bb2dbc231831111b92b1e23181568b5f1d5c2d74a878746308c2ed441b88e20bf44e28043054a074220bc417083507761f6895503b90c5e1568e031c310a4e5b482b305360c5c1498b650f020c6a162c98705891ea62828a5e8ab3157454342c58cd22492108c66915c907a656381e90ab21ea410882c51e650ab656382ac89e32b1c27842c1958e0b0231dcac70c75091e563824684972b1c125426b958e09aa572cafb123507760ee81c095572aac2878b6a95c73e2c5b789151f2a19b43af84411f492b865b482b105110336066804d0b6112965b783110a4602642524adf80aa090a034c3e100d20f5a56ecb5f132a186c2eb486d9d7a21b218dcb7111de0c6a56dc0530f292b6640e881295af27544fc4ad59e421a04569c54f1dfd1f9e70385450aa21f9a265c0530425132626484cb03812b467028dcd0c05243e265890e89fb13f45558b6a93b711047d049439312260c38b490f8992243a499c93305e91e3615285a08bf7250c2fd43c996d206ec1e44087810e276a1c6cb6d07222e641c6478b8f161e340d54acf9d86117c7624acd96da1484029838695971ce42d74ac9915a21ba42ac77f10a9136629484d9151122f65b889d111792b1e71382a51c4908b61168d931b352b1676d88f31db114a62948b6c95871cbc43e8ac1940a30cc503439f873e2db2457c8af0e91212e0d8884a957b282460f8a0c95772db40298431070d2ad6103820316f50dce4e8837315d12abe32f858a955b2df43f28aff0bd52a9e5458c11150111f65b7847d0a420c445f284a6954b146c4f485ba954735fc2a38daf1b621fd46c882d092af085c4ab4aa191e6255a549cb2300112a1e0b281c294ef21c410b85e486070004077851b16e20c0a364c83f0d9129c6289883f102529b678e8f1f0a9e3bfc3064a6b8482090a2fdc87b0bf5106e20d8b7a94d3227c4de4a67921a281a532cfa109bd22f647788bc94bf3b342ab8b6c94b32da41458bab052122f657b88bc94af20fc23a446596de1654232847c8c672bf40f6462f8c6618bc6fc8dfb1be22f2c6f14a53930623bc4bd4a1d916a2a0a45ecb710b1e306c2cd4653818a1742328c3b916fa2bf450444c7898e194a165c4c70ca10ab615682ca84d309a46d9422d845a36d2329c8bd0ca5245645e8f8485a707a478c8f32859b0b343d482d31d5922fe1668ea8906b0b3475341e983d222fa16bcf3705ad1e260688a1c8a5314a45b142a596ca20d41528b5e8d4b1e243a8881b0d49109e48a8426943703e450d4a21802a28824dec0ef137926660758998949f10ac1db8a42945f2654517488781de221a494c8e712511c1e15b8706909702dc425481990322d92407c81d101d21662158b6c8e27172c389469d8d3a2da2422c7850cc2162a343c33d0d0d14be2978b6a81cf03c40734659809a2112260c0c110b1112e3be86590cde162a187c44b074a0c3c26046f78dee2daa2a3c6210a8d290e4c389748a771df429d4a418772110c41582fc947f22d445981aa947b2c642cd4a3b82422eac08d4a3990fa2a5c2d54a3795f6165a51ac0db16f528ce3c3858e946304fc0e14a2f8cd228b643e8b07124928ae43e8b6a94533cd416b4a27836e289602885b09447033c05c82dd16bd2886231880c907b2dc44738afb0efe20f250ec0d30339286e229872d141127e639385ae93eb2dbc52488850bc1221e07488e5110e26f24f8c88b06d527b65b885cb093117e632f85f88b532c142d4492995f61dfc49449eb81ce06aa4f4c45508ae06724cbcb65132e168229dc6610a750c66218841481cf03ac073877b06310b764c382dc93cf031c065819c8e6321f4398411f823e2e5c090464f8c9e19424f2c8ad16d5211605b81a31089278e2208b6e8577083c15d83d10fea364202ac05516c5277e4c3897493b7047c5cc812293b33c744ebc8bf1e6207a24e7ca5d1f3d260619889810a910f0e02983c2938b2d7c17e8bf508e1270e3c8878f0355270658085a8937f161460c85d0937b11dc338c8750bc90b5633882d4937710d4029812093732da445988b5136a06ac3c785d0936f2dec28a8207062926d6459851287fb22bc1fe49b396d2) (ReplayFast.packedGroup 6 0x25c46378a3f0f861f040aa85e881b32d7c4c380d906b931ce43d875298e30a6c5a3451f96d202f428f4c6f96ca2c1c5b78a430cd2269c4cf8b3d147e05540ac89970bb620ac41983b894632d946368b5f0cd22c1c4c38a59054a05e44cb823b06ba0bf43968a3098db2da4062851e98d73a6c70885511afe230c1168b8b1bb6378c6f88e071c3a0b0441a8fd90c5618bc123863d1f5a3ca41178b891bae264470c82ad1d4621b475e8b870c7e191460787fb171931a675b8c5098cf260c4568970968f00fc5a3485d868a2172632ce1d058113267ce84c91f3d318e4b88b6d18c326241b04c5f8ef220742e94c5d86f2293c29f8b5e98b7144c23b8a88932701a401d899298b336bc5c4436186c20d8a61aca85186a2a0262bc0c10b611aa644c86a895df094c5774a21863a288262ac8e113b1310e1d78c4295db0ebc5764c538cc22182510c2df14420672628cecd1719313e01f895086df0af412b436186de0d82626c2d107a1312e0f8898f1022343a5fac69117ea2ad22d8cb6b066616c2624c041007e16aa623c3b706f225d44c4836a90c31df44304c458efa0932621c08f07ad1e463c88810899f133c7cf47e18e6e292c39685b38fc216ca620caab096527fe1e88dd893f727fc4fd891a979f2dbc7d68c0f179e3f6261fc3d10c0507767898f150fe20772607cf8b16de3de42208c0e969f172c5a78b70987b3a9475b41dd92b6077261bc603161530ce7668b8d1de521a64348b8c961b2bdc5864c2d87562ba2613c87d15d53096332895b1249308e5b68305072a0c92610ceff1be21f9c70e82c1106a37b470186411d76386476882ad170e3a8c3228eb704ed2fe670c8bf8981f3bfc77c8c0e81170f841ee83050115307670c82ac98370f446ec8dec904b0f84034882498270c2c1eb4c1196d600f41cd8366981f3c2c32686810c9e28a432a894918133e54603cfa509d6218a3c5cb710f160c6a1b5c36b16d5300e0ce8c0186160ba220bc9c70c490da65b5832f082e222c1b449f196d60cbc4f84bff80d20b6a5fecb6b065e16c401b8bfb87fe0d8a5fcc2ad172b1fec5c6436b86d62e541b44bf795562a2a5fac58700d10326064808f02311d8e32a894909a31d8c3af44cf899e13440e0475d9f3a1d747cf4bf39dea3c1c7758a6c97e315e45968ab517df0a840e949f98e7227e25f1c089023d1a1e02680b70d0d2f3e4e38be28e6b21f454b8bce8e3f0abc08e45af8e3e1cd42d74b33844a2cca5f6cb070e792f96270862690ab2bec42a400d806a00325f1caf711fd2f861d3841d018a10525efc0931261038607088c497b70be44bd4b05930622b44bd4aff960a2bfc5be4bd7835619e633c884497ab21f454b8b07140d092e125826b0c162f4e2ab8e98920f277458c8906979f1cb45084bcd8c12182a5e5c87111b12f1e1d3841d0d1d07b64a981ec978b1dec3be81aa94672dac20e836293b72dc457d8a3289ab2d9458384d481430a24050828a8c2f2da43a887870ba1137e7c58f8113b63e4426f45ef8c2e1b942f74805910620125e0c17903852efe1d3841d0dfd1b263c986c889bf3e9c26f42e5874e0b925ddc87d12312ede3c8867a96232c445be4bb596d21d442e84bb397662d92550c3a715412ece583872f132d2ec65b1851d16d92ebe0e58a3e975b2d940d58b630ef61c9c3c6843a81b32dac02180d8975704fc17e4ba98cd2088e58382228ff73abc5b68b6b1d36155c3fd4ba78a3615aa5d2c9870bad1ef63a2873c8cf719ec55747b7903a1edc3de8813049a144a5c0c66917012e8e30f899510fa16aa4d5c7f103820fb678983ed1e2921a67578b6d1d4a3adc434400993560022532cfa51f22299443148e19e263c543f888e1087d204632f8810961b21f448d493390f62c322fdc5fb12652e864d2897a973f11cc17e4b9d839a070a5ccca7b0b1d0aa64e284710c3e0742153c2a916d101161538b68806300c402242a7852e0a9c1484b978496182a5bfcb6f16fe06aa5c9c6130bad2e46583881885530a5c1548290967b1df440847e9960e27dc41345b196d600dc2d8837d06cd137e26f81eb0ac60ddc1dd87e893b72dbc7c58f9113b528d62b183ba81b30d8c1b380d914692cb62bc857b16f52b8e47189a51485263e672898e958b2cf457142bb965a339415d41e9958a2cb467281e884ef2b1459e827691272cb467288928ecb2cf43b2475f967a1d7a305cac50c1519165628644878b2b141e2402f99ca00ba125cce5165a092a164cce5165a0b22285cce5165a142a27fcce509fd17fe6728b2d0bfd07c667281f087a32cb41e8462d965a18b2005cb2d001637246f04377967a0dda1ddcb3d07752e365628ee297172cb46e34b89965a37125c3cac51dc92e162898a8c9707265430f85d6970326543994b7f87d21ce42ee4b7996e215e42c385ec808b01142d84b7788e61aba59acb650cd22c1c2fd8b3496eb05e459a414d82f205324f8c41713e11d4e3f0875296e7261c4b84b67806e00322ddc15d0b752d8601b80cc8e2f2dac20e871684d72cb45628ce51d5e09aa431cb3d03d6218a356c21d0d591d7626481cd0eb924be2fe8a09186a24ba5aeca990ea22a0a5adcaab03a5237e54b8b6b15562a6446f468996e223bc3444b59965a339427f87f507a11d26314874896af01041404b558c062d4e30282ac96a3)))) (q (q (ReplayFast.packedGroup 6 0x2dc43bc8529160e08cc4cb80df16ca028440e8669160e265c393877904662dc429485f30b962dbc4e3881d0ef22ce42e987b50bea147c4da8a8a81bf037c0a68b6f138e20743bc86030ba226d428f8a8a829b2db44c38b070cd220745b5842b065e2f840a640df96ca20743348b07132e1c9c3bc823316de271c5b9898716da22cc51f8a4f0f6e1e445578603012a1eec37781590172037a301caaf0f6a174a2f9c77916e62db445b8a3f188e1e4455780950f6a317c1438adb16c502865b78b6510aa028210ac0c5007e1eac0f2895081b32dac1978215035a0aea050cb6516e22da45b580d916da0cbc2e5842b17c22d7c33480a116de14a44e38b07019e2a2441389fd132e0a9421d8b62857708ac114851b13d20aea2edc2a5132d03665b880d916be0f345b145b1938e27ec54440d996ca2dbc05080d9130e19a429489c713f62a2206cc0a10a522dc42d88eaf16d62db42ab8b650cd23a6c6bf88c3045a18ac5c58dcd1bb618bc70882470c7a190c5b789c708aa2a245838a81147e1df46258aaf15462e246eb85451c3a0b0441a8ebb1da22e1c32280d9055a38644c887cf0f7e1f342ed89f30bd116c65af83cd16c5147e58389fd104d11563bd89f887e73a6c5b58b6d1d5e155c5e6421596d608a41158899074e14245fe851b13d23002050cb7116d2028459b821516da2dac284822904560c741f983ad08aa30021f9c2290a36279c2d842d996d600fc45b853f16da0df462b896305770b7c60042159d3638445b285511afe230c1168b8b1b9a376c5b88b69014208846f18df11c0e38741608835179208a411587811fb218ac31782470c7a2dac7c58b6f1dfe3eb47bc8b0708820b641d38899085a033c20a8bbf13122d7c67b8eeb104e206414c887b10ea2a8c0fb8b891bae264470c82ad1d4621b475e8b870c7e191477b8f0b0c9a08545b28b5f0cd22c1c629847307e62eb210acd0f0576180c30384f106ba2e3477986811e0e0b2c32a875f1f4a3e544a482d717e63c743f883ed042a364c13542d996de11045b28f791b9a3e2c77f82d887e70444238435d9d361ea45b542d99e523a6c70885511afe230c1168b8b1bb62dc45b482211bc637c47038e1d058220d45e48fd90c5618bc123863d16d63eb45b68eaf0aae3aec3208ed1170e19143b28b8d0ff60ab470c89911bae08bc5c4428b94a220c20afc1110bad05665b2877d022f156406ecbab0bad02865b88b690142172c067858d056e2d8a050cb7101ba02844c3897081bb2d7c1e68b62814303741458f29014229e408b8b6d116622dc5b2866916e22da477f85291f5a2c1c0ac8bad147e032c06381cb05be300a0accb6f08822d9474d8d7f118608b43158b8b1b9a376c3178e11048e18f468781f115462e246eb85451c3a0b0441a8b6b16da155c3208eaf1d763b445c386451fb215447c5877d155e05643e687cf0fd2176a0accde31322386415687fb171a3be4785864d0d0228a426386550c3a0ddc163823d0776158c2758fa51f2a24544eb8bf30c16182427886070c0607c43e040dd96d60a2c28480a1166e2dc45b480dd16d60a2c28485291486261c1db8b6d12e222dc6088b631736308c5b28c53130e25c44598b63147e057c0ac815514f2290c4cf89a70cd22cdc5b78b0718de265c2f48b13054a20ac41987e30be60ee422e817903820e8c1f9824904ca0b644ae40dd96be00fc14d870f16920d7459b8b69116e037429f8b6d0a3e0dd41d682e886bb25c44c4836116d903762dc80dd166e2dac45b853f16da0dd41bc8397072a315c5b182df17e90b6616c888e85170a2c5b789c71e523f647088b650aa23734294822f18d60d745c4898f1bae1f0a145cd0f05150a4e5c68645181d0a2e7088dcd03e22a8c5c48dd716ca3ca47ec85510f85028659b8b7116d202842e580cf05120adc5b140a18142343c0f886f9166e2dc45b4878905262d7c1458f2916ca37345518b891bae3f6470885510f851e267948e9b1c2235fc461822d171637346ed80a11a1e07c45518b891bae151470e82c1106a2cdc7ec862b0c5e091c31e8b6916ca15445b58fad1bc6264470c82ad1d4621b475e8b870c7e19143c48b71014238445b28dcd1a1e07c45518b891bae264470c82ad1d3635fc461822d1716376c2a28e1d058220d4751886d170e18ac31782470c7a3af431f864501b20a2c5b4478996be33e442882bb0c06181c278850514be2e34607847b18e10a4e5b480b905250a2e22b845513ce2dac2848b3716da293c2d889e9011e037e56d8b6281b33ca47ec8fad181e1fec5c640a196e22da405080d90b962c2206ccfd916d22dac29480d90df22cdc23d835d18e22d7a06ccb651b9a08bc5c48dd71e521be4708855106ba263c3e140a1966e2dc45b48b6516d628c42848be708aa115c59e83a70b961e244f68c6d01420a2c06f858716be0a9414e866901b20cbc5b64b3d96d62d945b48b6f0a121be459b8b0708f631c45af8a430cd2261c59e8971083628fc53786bd0dc61b9435a815502b2057c22987db18e62842518cb651b9a2cdc5b88b6918d6172c5184bf985320f3467b47c39d3635fc461822d1716376c2a28e1d058220d4315862f048e18f45b58fad16da3abc2ab86431d761f047688601170e380c3228bf9181d1f066bf8b631b261fd4626435d96ca2c1c3348987167a) (q (ReplayFast.packedGroup 6 0x88c5b240e196ca2dbc5b58153007e2db4070841d06c22aac21d80a10a522a2c3c840e196da2dac0a9803f01c21f3c5b24831910e144a070c52901c11f3e5b7843b01421e4629d89b508aa28fa0a9c15316c91d2e0d18b6082a7028421d8b6f0a52054c5af88870e96144c540415396ca1e440a944cf899e3e723c8cb5f0876207433480a112ca22cc45a82fd0bae247409f8b3482a72d7c21d80a116e60b745b289a3133a2d7c4c38b6f0a5219a43c888b5116624745b78a870f9e17d451f89b502a62b2a3e7c9350f9d1fee7078c1c876b0ed43fd48098ef2204a3fdc2f713d20d723f4ce0316a51f3e49c85e28bbf0bcc22985df03850ace11082b30a791f364898b5e8f872a5c43e8a068f7f1ce43bd87d488772dbc21d8b7113ba028458c8b6515f6166a21dcb63079a2dbc4e3843a8f7b10445fd443b96ca14a40508b6308761ef45838b5f0cd22da42e581a1130e1d2c15b8289101e1e044cb82330e4e1f943ef8a3f15162a3c54a82fb12f51ef621d8b69019d10ee5b780a1087627744948b6488772dc45b183cd16c602842948b6516be2dc43de843b054a1d2c3348b07132e1c9c51f88908f7b2d7c3a5898716de2c945b48a2312ee25c445a893716fd1eee4d28b048f6f28a43b1cf8b16de3de4220876289a3195426847af91562f2c0d54789932a2a6c3c443d187a21802162cb0705891ea65b482b3044216323c8cb5f0efa2a543c4c8330b511df65208b5e8ecb260c45689788ebf2aac4e384d88bbf221443d85de8e2b075c5c781d4845f08bc5c4470b95462e22384cecf17191b7641f8c5e8d7b0b0c2d142858b960a12082c66b02091aae1db820a8d470a6c0d48b508cdb1544701464182a22492135cb631b261fd4135462b93260f82305c8990109181e1888bfe8bb722b44e8862481432db4050852116c5143621a8c42884b2dac01f84250a1a0d82075c0eb12ad15ee0e988cb0bb5141e0658b66839f17f40e7441f8a0e15ec20f4605856e0a5220fc41f05461762301c45713d2087c355427584ea11d22ffc77914ad17ce33b88448b632c1c3de45638eae144c45587ae8a9b266c5ba451f8d8e1c540e1450b952e21f43938a108a072c9c58d83ba89e30254622449d96ca19a4384870b08472ab45b240a1814222b4294841716dd0eee5b883a715cd0df6583836b8e1e07642fe8a0686d31cb424e435d833e2cca16cc6dd09650abe15e8118855b1a8c113808084af2dc411085cb15cd061e51489d7098e245432a8c0881c32a2c4b88aab18c1037e0c3819b0d7a18e206dcf950cda110460340a196de2d9442a8b6d16d6037c5af80db083a00fc5b7852906c22aac4e38a8901be2dac5af80db083a0cbc1b58529014200fc1b08aab16de271c545837d06ea1434281842b16e20e9c5b2877916c6149c4da86610b16218404a893107ae0abc2c3836881b72db45b280db0a522dbc12b8b6b01be2d7c01f850906c226244e385b1186a11540704297907e2022070c661147d036e74d8d7f118608b43158b8b1b9a376c31780df131e2a8c5c48dd70a8a18ec31e80db1c1e3874160883516d6155c3208b5f007e3bac1e28eaf1d763b445c38ef71dfe3c2c32680a11e5233e47ec8b650aa21d5c5b18d930f821fd43008e031c320ab43fd8b8d0d0228a42638f290aa23e2c5b78fad138e110407086551a1e187442883770a160b1c303823d09e20eec1f9856317e62c3a149c20317dd098648a8f9484af2db45b789c701423a6c6bf88c3045a2e2c6e68ddb01be263c5518b891bae151406d8e0f1c3a0b0441a862b0c5e18ec31e8b6b16be00fc5b287790a52155c3208257186a115454488b7147e0384555853f18ba19842c5837d08ea0254161893084af2dbc4e380a11e523a6c6bf88c3045a2e2c6e68ddb01be263c5518b891bae151406d8e0f1c3a0b0441a8b6b16be00fc67c8fd916ca15447d6875716c6364c3e080e10fea18046878e0310a2386428582ad0c0e3a8c278886d06ba2e1c14940db96d6037c5af8b7101422dbc06d8b4f050a2db206dc0db0142037c5af8b6f0ffe2d9429489c708aa30d454488b7147e2aac29f8b6d0cc221846228379012a02e456d8b6281b7028406f8b6504ae2db45b5850916be0a6c01f8b7101b60d8459b8425084626245b18b490e1e315c4b885270a2a0b7c55a88b704c22fc42c382bb0931095e5b680a116be0a6c5b28779052e2d7c14d8b3716c602e415b8256852f204c5b182c3034202e412b428588560cbc5f0425796de271c0508b6b16be00fc5b287790a520a145b5855716de271c0508f291d3635fc461822d0c562e2c6e68ddb0c5e263c5518b891bae151431d863d16be00fc67c8b650aa21d5c5b18d930f821fd45cd86011c06387c16088350c820384687825710a2142c6f186050bfe0ab42788ea306ba21b45c68b870c8a2f3a142c813186a2a245b1883f116e2aac265853f1192049c16d40e18a52314c51f8a8b1556318a06dcb6b0a122d7c01f8b710ef20d84212898912ea25c41db88b70a7e036c1be84c10576098414281c90cc2218462289e9012a15cc51d89310af20382142c8b516de28fc1f48acb0bfa31c40d08b6284c322dc5af8b6b0a1214fc1be84c105760dd414d803f050a0a1c4648b4905b60b7c03680790a9a0b620acc05504c1053614b829481bf2d9433480a1103a) (ReplayFast.packedGroup 6 0x1e9a312c2870ba1178e40e85d08bb319b45b245ab8f822b422b2ce030581153e58387270f662b5a28acaab138e2a2a285c2010c5510f6354819c884b07c414c8d0f0a0e33e21d1c3b712e503862f18c0d0745036606c8bb116c62db429088e301c1073e5f2815881b32ec40e7852901b22d8c0508b6d0a4210945b78aab138e23c44da8a88884b2d8c5b6852116de2ec40e78aab0a52271c54543798a2602dc0d543758ffe2a020f2c0f90e5a0d4a0e7c52901b2073c0f28bb116c62db42908b6f16be2d94334881d143623c40af828e857723b447885130879073e5d88b6316da14845b789c70a4e0aec0f288f30a52036447188ed11e2144c2b28c3516d6109445b88b5147e00fc29f89c315960d841bc839706ea0e545fa81ce859300fc20e810283cb2d8c0f2852116d90b1e5af899516690aee5b282bb16ca2dc457d852901b22d8c28c8b6f16e21e4c58d87a081b32d8c06c852116d9083e5af8cf9041d0aee5b8883d11de0282148cf791dfe3c2c32687b6851f02dc51f8c3484ef2dbc2208f791f1609dc3b18eff1452153c79040d996de2d9406c80b703ca2d8c4788a3f16da147461a401980360062146cc2915e1006600c801d0fd90856768864483cb2ec4070418796ca0b2410a40d9830e2dac4c188ad01b2138c4b188f103c9061e06c8b6912c623bc5b885cb1c222d942a88de31afe230c1168dcd1bb637c47038c6516c61fd406c89631b26366c62c8dd71322307445f88ef16e22fe43e082c71d4a21b40058631059a3af431f864509c6061c2908b6c830f3ca44778fd911c63bfc7d68b6f1f1611044e38b6d13261ff449a83f31e162fcc3268681030d08562a88b0a81b32d8c06c852116d9079654b887d0c4a16ac088847682ab08044d440d9969e2dbc0aa8b6f1c222d8c3fa8d7f0f56151c62c8de3118608b46ee8df10fce31945a787c115a2307445f82c71d4a21b4005862f059a3af431f864516ca23bc7ec88e31dfe2ec47d68b5312da271c583841715163a6c5558505042a2d7c334829115562dc45b481a11402265c1528b6d0a2a149c06c828d054e0eec14781e50b0e0ffc4d489f109261762148cf7916da155c62889351e16193434082cb0ec60b5c1f98bf282ab2dac4568b651856271c5838745152e21f42d58111042e1dec0aa850b1492114c3a986670bd10a365b48291051a034c15d4b5396de38445b187f51afe1eac2a38c591bc6230c1168ddd1be21f9c6328b4f0f822b4460e88bf058e3a94436800b0c5e0b3475e863f0c8a23bc7ec88e31dfe2ec47d68f29138e264c49a8f0b0c9a1a0451484c7158a275c5f983f3115a18925a7cbb116c603842908b6c842b2da40d082148f572da43d582b68f1b1c3c465878c82bf30ac0af8216967b17244778b70945728ac2d54ac790fa234215dc22904560c7415d4845854a0a6c563884496772da411580c70b192cd6422821696670ce45df4b2780b60f5a587c05702012c266eb899093272db4757855718d1203619f880c858f378c4c9423d858e08f2576c81d10250486044812095b3146c3024ac78cd22d7a556c2c10599052e0a584ef12452a9678e82d68c0b02e43024aa381760c62543c8bf1d7529de78f82d68abf251c2af4a69934e2a4a36bcc050fb51b4e36b86d30355297e57b898e94af06ac36b8a518e4e281a527c99b15ee15ca4decbb113791b6628d829b052915d63bc87530ae919b6334881d132d1806300866c897b12f436c82a50cd603fa4bbc0b512ed236643a88d88e2f2dac19c871686a71de43a987b0859f1cb41a942b985720b3a405c8cb0b411eae5b4829910161eac67b47b78c9e1a043db4a4196da3abc2ab8c209287250c5af4a3b8b322bb2518c9911839127e5af89950c261f3224bc49f092e15aa511cbe90ad9220644081c294372d943c1881d1751181614d81a10c0927ee0f882d093f33b444894999874e266244acb69034222524f9c03f083a04024f6c51b0a7927863bc8ad8937b2db4070852116c526662ca856a93272d946e68551186d258e27189628c133a64304498f939223fa4bbc08f02411c267868f208c1314143848eaf0c111ece3d987b092c72db4070852116c525767ce890f1f3d212658e8848901b0ecc40648dd8026003c46e4939802e004c55248a98452004c56340f181d203c453446c9915203c453b463b90461b22075c0e501d516be4f087830b5d0b3631d82cc848f091c166463d8c7618f21bbc2470c790b1e1bb82c685730ddc15c4645970e191249acb871df1244e5c38ef684d309a45c5422d845a2e2a160ce1f058123266d88b88918b167c5b78b2685530aa45af489996762d7a2ffc5ff16d1224662f8b68911f172c5e3430381d20c0a443cc5f16d10a5e14b8b6890c3317c5b4467b91d219ea2f7c5ef16bd21165c98b5e8f9f2e0c5af47af81fa286a3c8c0e913791e3e07289988dbb111c0d284f7102d141e36e8b6888ab23c4629435d88ae0d7220fc5b7083d02de4e68454801b02dc00642eb85d62d7a26ccaab09b10cae1958b6e87971e3c4e687390795098e124826284bf015412f425d80aa0972132c24904c906b60d68506807300e40948205008e019a3a5c3e90f5d1c7e462871f16f503860708b6f0a5222b420b42e985fe0ba221dc2e702390d86152829b0ba103865b789c701c1088e19d874a82a7))) (q (ReplayFast.packedGroup 6 0xc74600406f854a0a6c2eb406380de018c1ee48d5947e2bd2463c19d063a218e45d8a248f5b2d8c0d087ac8f6718845b18d931b361eca42fcdd71be61f9a42dc8ad118d1e7e5af8669130e0bf23b3c2a50f0209b42e8472b8cd22654492471b88561c3618880688e0f2d7c5b5803f00d61c3237ec5fd054a01043b381d08bef02242fb806f023510be412842e8deb3e94365c4eb10c5189654c8a828c2f10c40678ada8b571c9c3cf459f81f618645bb45418b560b02157c12717c5023604682ae828b05142a0459791e21bd226ac7790d3511be04a86cb02310fd6102804b07e910064c289c0869b13ec42d412391561e440d540a596ca048c20080a506620d0c5b588b713060d344b8440196e223bc13b434d814a23c447686fd06622dac5b2834d10360d041a38779034a26fc40985c90a360b0c05c829b0529048e052834306622dac45b886f02450fe62ca83110a1a160a091c12316e10c1e3bb88d50489048e052833116d60d0c4c188b712e22dbc052851d11c612e42ca83110b06143208ec12705ce201c1838388814b13545b280a50df213ca052c4d516e22d9405288ef04ed029626a8b7116ca2bec3c3881b0246029428e8b6f034a11bc5b784d516e22d943c3881b02461474395811d16ca2d0a08ec0530e0e10d4498809511de02c438d859f0952047405c80bb08020fe2237cb6b09ea1d4427686170c4a173459e859704e22e642cf8b7312e2082c2548b5f13120edc29f82db10be2b6c5a1411d96de144408e812905ce11bc18384ae94bf10ac025805104a62092128c43504a1135626a8b650ef1201e1d0880693e3260c1fe89708e970b8c3a549ed91c62e8226bc4d7122d250e15286bc921b0adc4f646bd80a60f0c35e811c89bf0f8c26bc0ad070d13563a88b65103613542e485d089ab048c227873a891709241c34367858627c216ac2d509bd048e54c8b6502462dc43c3881b09ae2c1c39789d114ce163a091c75106ce2d943bc8b65160e11645b7848b16d611a42338beb14be014c40d80a50a3a13543348b5f09f61a1c29f894b15b20e542d182c3024514be5af890f12610d9e54c836716ca1de45b2881b09aa1984297883d0b92242c23b452f96ca206c26a866116d621f44c1852e86cf2a644868b65014a2a8c1b387830f0a250a1b3cb65160e1cbc503887d16d6297c029881b014a147426a866916be20f427d803f0b9218941b385a3072a0b0c0914943947e2dcc4a1897095472d94583872f140e21f45b585c71079243654c8b65160e1cbc40d8a07121a2eca404c83f1011297e5b28b42946f01440ce4a0188e62712354c3950d51273e4778a5e93970f14323493985b607041828392882b10ac1d38414921f0edc218820a91b3107417b8aa2909f0c1c1ca83928f5b2ad40fd4747834a1a440ff47439096067236bc1690dae1d1a398c66109a91c6615f82b48d530c141c84591939623622bac74316d514ce5b589950e622daa296c24915750e16583848a838f114c5068933070902960528b71038e22dc1a1833110de2daa279cb710f0e0c6a245caa9158509de5b8878715f61aa20e3c0a516e2071c4ee849a838f10d4029825116dd06d602583e281632dc43c38a36814b1d445b2881b038e02941988b6b069a1de41a3851d116e09dc2458053086a06d427980b9056e132c56d808f0b06056c05882e689e71de440d85d082b7056c0b58938836b13cc0da82c3011e24c2245c779107e204a13bcb6b13062d9440d8b070e5e2aa442787ad0ae9071e0e38b651036172413b877888ff070416d804b072509de3a885d0838f2d9443f81c70df2113c583872f1532281a10dced112263abc7bc89931d6e3bcc786864d0c9e09da0e3c21b16ca206c43f847f0ea22d9440d8779038d11fe0298435091611fc2968779086a014c28e8751103613cc1618533011e24c41a68b6b17a22cd2299c51d036a028c1c3452d90fe147427684fd17a22dac0738a0089e706e42d1448b96ca14cc1288b6e84372d9443f821b0df2113c583872f1532281a10dc42b074e2d9440d887f0a3a1de43a8821b16ca206c3bc81c68437014c38c847f04361de440d81b91769086e10d84ed09fa13cc5e8848b16d60d3455180bb0832039c296885516f217b42c8871e8e3310ac5b2853315322c1c39784d50a461c645028669121e2d7c0448127169d105605f841d082911fe28e852308fe273a5a7c0bb023d2cd627681b9176914ce54c8b070e5e2b020e3c83f1025048e0d284cd012e0c5417381c1038e048c0308532869b2d7c334834c95e30b8c5eb4ad1811224c2500c52d18cd06d60de81b48133026404f88d68f4b1e945b549f182fe090a3d9c7f518b112965b7859509491c0e02982bd0f65199641c85a288871c0c22186651389273e3a884ed037226fa3eac7d30faa306249fc9cf1f39221633e82f3110a2c9449f4991947e25ea297c52f08ed258e2c88b7a8a5b2dac61588f1042e0ff429642b58b220ad2436c81b123a174241ec4fb0a61099e2a38267119110ee04b843a89732dbc2ca88dc810f049c04344a989522dba058c0ab01620e22254c173097212a23dbc0ab01620e323d9c43517bd1eae025839b12d506d60da819c8f4f10ac20a47a18f0e206c2e84763952e271c5c246019b9a375c3008b648d53165c61d858e8cdb2c1c3938669103a) (q (ReplayFast.packedGroup 6 0x10f619788d8882b0cbc20a425384a610f225ec819097916163c98a708a6f1e942e145158022218a272c0f90b3d12d64c1884483cb04340f2448b91f62122241c5cb17c111be583873481cb039438243f587ea2d8a0b1c1630dad10be3548b6c84a309445b642c985922d7a0adc00f02b5103e2f18b6888130cc441e440789f614521e4c7ab16d90e0e4f98b5e8703210c534437393322dc21afc83f13c10ab64738906855314a455b428196e2169c618858e843b16145b441f9858611ba0ddc3b70915064e4df8b6883170d143b5416d868e212a08cc461101904064748bb6813f23a433c4081801e22a203dc0e90d9101165b482210089016651e8b70804b00945b5832f16d900a63ac85130eae085c338402596c6100c208802501260af408c805316d9009602c84e516c6103c2048411116e0094040805916c6103c208809f16da1394012833f068a00a40ce88b716c62774477807b06ba13cc5b2409f96d20684570408196e22cac2cc8499138e2a5c4cd808111a62db43ab8759065e01fa040cb690d4e2b8203fca97138e260c10b887d184e292c0a5407b93ba2d1420b8af70eb2309c5098a1501e20dca03bcab10e2100a601484e5116e009402c8b63081e1024208809100ee19ac03d802508061d5c3ac8329039227743dd8563049228ec2798b6480f7234c03d82b1052a1a341528b5f16ca0c7c460842e80f727744698a8103162a6c5598a5311de267c5b287870d3a101a039c2fd054a0aa2014c8ef005223142cc80b116c900a627288b716c600944ee81a1166e067c5408b6d043e294c4cf88ef0f7610242018029067e01cc048859d114e294a039cab30a52234c54d818b177a2bbc124838100e61e1c5b2407396c61a7c23a81f5107605fc1d58b7d03261782012c05909ca2d8c2078409082222dc5b7802500e601ec5b4875b16c613945b78025116e1044204840f00b22d14039407b916e06ec5a240738b3a2dc42b586f9152e2a0c3ad83c8804b2dbc2ce805909ca2d8c2078409082222dc5708073004a01fc03984e5081e01645b1841115c201ec0778903116e1eec52989a716da0cbc1c189d116d6260c43e8b450bb62a5c2b185c502da098c0c784b5157e2ada03dc41116c6139402c840f15c201cc03d8b6f0b3a102445b835f14a6229c5b680910706087c46e868880ff2dc42b5849908c61be44cd81c9012201dc54b866b1506144c476867e80f722dc3ac8b4480e7100c2048b6316de05ec2ce8b6d06221484253838903f2027c3dd862a80b301641a28b6c80b3016419f8b6c80b32d8c20884830812103c15684e5043a2da45b2878116c622dc0808059033a02040e5807f00f601cc1128281044a072c02c808116c61d64194853685031d9c34f85e30f422d7c2c5828113ba16045b6458b96c60ca429b4101916e08745b48409081e0ab42c581c908220fec5b28227020208c42794483857a024c241428195022a0c2948aab15be2d5c0e8410196d21e043ac87670b0a178c0808b5f008200fc1408b6b0d9e294a2c5c21d16d2102420782ad16ca1e041fd8411116e0674040858b0eb21d9c2c285e302022d7c020803f05022dac3678a528b1708940e58b6916c60ca429bc2770b022db2156c2ad16e113961a18b6c8327064c57444078a6e30b2132c9d11699028e0518b5f019e2da420388ad116a22cc5b58b6d13862d8c5b288370bc6221c1868b370a7215fa051c0cf16d22d7c5c3896512da028c45a88b3138615fc0e58a3f16ce162c33d8b65116622d45b489c3115a2dac5af881d0f9a178c44380dd0086096453a8a790f8a1f1c31385dd0dde1394132435581ba2dd2051c355019e2e1c203840d01450d564568b6a81472db45b1800116d222d44e18b6f12ca25b445b80a3002e00545af865f0bae21fc48d8b0716c9028e4dc89b507d228fc1528acb0bfa2e34051835515761d7c3494b8d802e00542eb435581460d545b04b8b93922be411b4b8990fe246c5838b64970f22d44598b8690db2da43a8886c970f033c5b4875110da2d925c2c86d16d12e0e53682d696ff2db430383110721029e053807d0339110e2218b5e96f70b6c5b04b678cbe28fa5b0cb6d064a2e6c1c841c79532071a4f2cb6d116e20f44f24b53889e1cea532cf791efe2992038c78715f2169a024cb6d00e2020c16d804894cb2dbc7c5844114c915762ae8b64966b2db41a18b34969f012c18a44cd96c60adc2664b358a3a2aea542c43100a614422aec6630ab91c1645885130e091eee47187ba8b0b161460a847491a7234c5424af5977a07d2561ca97007e2daa41bcb6d0a42014c4e08acc8dc304bc37047d189f6313a2bbc3b7085615da3b9cb690a36279c3b947b796e20e9c12b47318eee1de4359453f8ea21f42235c73116c910b600b801105be16641eb440b96da0edc2358b9b06490e361db842d12e50bfe5af898d106d013e5b58b6d0f6e0e5429f4049871a0f8c024804f03820bfc0ce4087857a021a01dc03b08152aa65be83b914c6148a47ecb630d2207040b988d68e87160c3a1474782e21d1a217c8ef11f90486093812086132dbc10082050d220c2421741d78bfa1cbc0eb4aa396d2205441c85d294cf2db42948241070e27065ec838887532dac43e8b6b152e0ea2193c32711a730e4541430796e21654231856e848b0c1c46982448baf) (ReplayFast.packedGroup 6 0x26fc44887570eb20f8400085130cee09321f0c3e110ba1fec4ab49bf8f022bb24d7c19d05be304a216c43501260c2c21642d185320b420f2c81d0cd22c1c0f249a981ee084a4ccc053086224c2093c127011204924b1c2171379257e11085d292a701b40e0468596d238443428c1c8ff722dc14c8cf70cb22d8a1f0c22f0167146c4a987fa815702ac05983e092a71a842dd48d99b3631622eccc6505821a14707434b96ca37343008c1d0696088470742e58b8e0b92232c8cb16ca2c1c2ec40239506234c232402196da008401188d8924f23cc1d38970924b0c145b645678206152c2b348958442225238cc5bf0e31248e5d28b5e89072dc42e386a105c910465b28787090610423f9c8e312451fbe5b4883f0ba512e65b78521097105a639681690fe61fbc45c8a0c920f37c470348fd94b629845be45a5952e169225fc4bf12bd20f626688fc864b2db419283890a5220f2480c59714ad23a641c881291bb11b4204442f885610ba46cc42b02c91b8e3718b5e919f080441248c191822d7c05c416b82d607f2466c98707db19a435741d38fe20fb40ee8691007a26a40e985fd188123060678a1b111122a645b867e80fb015445b8311085614841c3402796c62db421a8053070e01f40134899924e299a444c20b130e22d410b897490c7082c5d782de87972d741e58a3e909723cc521484988aa14f451f4845915a105a1adca9906b5210e57b8c26907b22dc1988c34831306245b845e396ca2d7c2f18354904714a4203480d82e208040fd48038bfa1a4a3e7c8f110211f2e1728b708dc72e2c37183508f8f1d2439e45a595862aac2d28b6a83ff012c10281fe8f8b00f410281d280b301645b847b1925e24045078aab0d250d4640e83508f27033c05c8b5f14361e4a186cb6d061a2b323b4c76916c51eae41187aa8cf326bc33c47ab8ea2204a3d2c10b01f61cf23d0c81d0d511e4e4c38101147e1d7a3c5c05316c605dc3b4c521048516965a58768836b2db416d8521036a169203ec07d0485029e053849a8edf144c2c2476b89c209723b4caab15860d8a3b3ca0f1816282a3afc973185e25c237dc72f0edd16164568a9711a514f63ab80b689df13f427d823716d50026590884315660022140c28116e1126e2948a6a82cb2db41978b7a8153032c0b280c713d21bec5b786f90935009e0548027033910465b288ef15f60d520b2c26f04fe0a0c143853d116e05945b580b9019e2d945af881d130e257c075866912e21f3447988ed008615b44cd87790b09059629e841102c90d4633182ea8267198c0e14047808e04ca0b2c53d116e0a1c141827f04de02e45af898d10de15cc5b2899b0ef2176440e866902ca17f406e88990ebe157443b8b2f06a22aac2774711953e1c42394c329119d13d627a88168e4713d428e84ec8107026c04181fa83a3010c3b481d08a9b2d8c1028b4e8a7b0a0c13f827904de1ca429e854d16d6319c05c8b5f0a9a2dac5b2881d0cd2286c163454d96ca0a0c14380b916be09fc394826f16c620744c3866901ba1de43e6879f018e032c5b680430cd2261c0d8867f03962d245b78611042e153442a85728b0b16842fe87230a120742176ca3f12ad0ba617682e8883720742c288f510a901ce20d807316d504465af8987103a1f34404845502221d963ab88d48ebf1f3c56e81d08eb7184c51c472996e223bc5b1867f16de09dc5b240a3814625ea1d5cab107551bd633482fc8ca710245b1445188b21142235cb65103611aa320c52912d50fde5b4875107ed14ce4568b44897f22dc33f429f853e0a52212c4250f8110867ca86570de90f0614c868719ed0c4e7ca8a64860302ec4b741ef92a6070a0d8c9e9033a0b7c0cac2ef180106462ca8300831316541e0418183620cf404240c58efe2dac4568b6b13062be44778b6b0a662d7c062831310fa1cbc4e88a110e8a28ac3d28181031205a40e186670c81062643e8af90e5e274450888ef032a19ac5af819103de06140c484210ec907be25f880283232be40f7887d0e5e2744508818111de065433381c314c206445be8af913a21cbc43e8a1103021f2c0e1431393a22ba458b40c5959203145b4881b0ea2194a0cac191124a1ec40ca818906250cae0bb832a8b671ca42d94735919a2db2388c8ad0ddd1c1611682690c422fe46c840c1818200d428a41fb96c607ec5cd81fc8def2da43a886ef116622d45c246ef8ea2234a36bc8b3116a1e2a070c0e116dd159e03585670ded1a1611085bb96ca3734584428193a20a0228bc2290b75114627d83310a2d0d2e6f1855116a90a0657c828086930d2c1a4868502ee1142364c0050d211aa65b2866311451a9e2c185308d3f29243a94451833a11442dd41db840205840ed467f96da10d41888acc8cf72dac4c18a2a8b4b22240e040599632016460b85a48cf305fc4a0467185860adc10e466d96e2288c24c40af8b32024c15e80af0236018c0e045e39436085a1aacb5f130e207433483550af917860218b6a8bbb161c4b145db8b32022a2ebc16104021c522e1cb71113e276a2d3c225044e160a2cfc5d10ba62d8c1618053034e090a134c2691b4a08b44618d7f1786369a12ccb6b0086096212dcb5f0082096a2c7c7830cd901fe03f8b6a8b17232c5038b0716c9047608e8b6c8a9f1dec2a74029936a00a226ac83f09a9))))) (q (q (q (ReplayFast.packedGroup 6 0x53444882471b2609a40a688911bc606dc0668a7d0c7a1ecc31685bb1559091e708824718ca1f9c6e68dda829b03344ee86f916c616045b640cd9b2609a40668e11056603340db814c856722441238c650fce37346ed414d96d22d8c15881b91c22364c13488a30172091c6e68c651bb6217c3d98b6d06620532066c1b7019a2d8c0528b6c819b06dc6c9826916c6099c74d822f084a18ec3aa80cd1b2609a41178ddd0c760acc11785bb0eaa10941338e9b0eb21d5c11782c116c61c4c27942c18e5233e414c87c10c010ace5568dcd10bd03362a082b3155a0b040f882990782343c67c881d019a1b5442d841d067217341d286ac85831f0430042b3845e364c13484270c7a1f020dbcd9304d20acc67c82990f6618ec160853304ce3a6c4e88751036d0b063e08427059a180416045339b2609a41598cf905321ecc6ee863b1c22091c6328dcd10bd0ace15982670a663a6a2a0cd9304d208bc6ee863b1bc61f9c31e854105990ace6c982690c3608bc6ee863b0efe186c5b181a70eaa10941338e9b0eae1d64394832905360acc132477f8fce0b342dd82c0884b364c134822f0c76383c1238c65084a109a394c8ad0e511d566c98269045e377431d8e11048e31946e6885e8c37099c74d877f0ea2239c45687550e9a20b430d898d065225ec36088cc91cf38446c982691a1e228c0f882470f6631946ee8dcd10bd1dfe1338e9b115a099c5a28e9a8e0b2db4197824e8677319412341b7953e22b454140cd8efe204a01ac035036e0cec066463d83e20a64687835f19f10e961d286fe884f37746ec854484cf1c1421388c3045a002c5b28dcd1bb618bc31e885f04ce07c4687822f1685237e0bd847c8fcf378c2a889068c7f1d6431f4705884e230c1168e1106ee002c3178dcd1bb518ee0058ddd0c5d076e28481da8c5b37746f887e6884f18b4310822d001637346ed862f0c7a1ecc42f402f9a1e2144017414d96da2d8c0298435029a109a316c62d0c7607c46878d7f0ea20a6467c8b6506bd18ee3828e1111460dda316cdcd0c5a2dc40f8829919f2343c6bf8d9304d2376c31783771c2218ea451c00b114618ba463c83f10c1228e6e68dda9123378c00586310c5e15446e78dda90bb28fc546402b80560702415c2a5053617420fec19f02ea07f224dc5fd158109064c6875e811b10c404641f5848214a45b181f5177a126a33bc67716d90236029808c90232acc12242fb85f20bec4bc480d8bae0b9a3f8c61514d90dbe029836e8f97159c0b086928f4f1be44ee87ca876323bc1d8479794f61b5a38bcb0717751c0643f887d0e2d1bd65d38b708de72be44e48b8b0386307c3d746c78ef22054474423196e208c418d44838ef220fc36343c7842e261c612411f82ce052a053cb6b0e2a029c0ea402d96da2cd4029836f061615fa015c02b005a0f1a031c08900c6047a009cb63156a069446b400f802e003c0098b7108da120a235c9d316ca11dc48e846a857f0afc15a45d58a42093a28aca83116e093a25fcb63115100de0ce8037118d12463cb881088e30ce42e384ec884300743d3440b866206e439143bd80a60dfa1a9cb7109e630ec59f43138baa11c2186cb5f0dce20ac37a42e18e4e1bca15dc01d08e90aae5b18053128102c65b888e701610a1e57a824285073abc5b683e10c862f4c41a427992921082137cf8b0caa0c4a019c19d0b0600cc28a424f96da10ac12741d394722daa0e8c87f123505965b68431061902b65b68b35068610c402980ad077905165b6830b0289053614c8cf7024d05161a0838681c72d8c0d0880c814f2e8c5af4067891a124451940278556053200ecb65014e009c05482e116de09fc1438067014e207400e89870cd2037405c406796d62a5c0a2401d814e0074331881d11450076033826f0506007455580a70bfa074446f89870f99019e05482e116de114c143827f004e05544e38a09014e2074334887b06a5007605482e116de271c143827f004e055425f81d305c22dbc4e3828704fe009c0aa80a7103a0a0c13788c104f207340858663003a2d8c15d8082803b0b6c0b28b63009600740e6854d0d2200f429480671516038c380896105f905960e682db03a60b845b78b63014e23041db81c1060a059420588b711a61d643ab8956897f114c3b38a0d0e5a21ec0e142bb8e5e0d4a0e9c287004e2d8c20482e116de009c053828701522dac54b827f028905564cd8af90ae505165b58b81149e21f447681f31201029e5af80b8804f2d8c05384bf16e2032c063846d16d6033c05c86f901520b845b788c1050609bc13c8027028a259c15d414596be261c4b88b65116622d44e18b5f130e1f3429e8b0703ca15f4021813f147e051422981d30385020e041815483a721ec3d840039e263c543f889ab11d6000c0e940a7897e2dc4053846708d2279a053c8ad014d1dbe63388f111da1dba053c6f9152e2a2c13c8283004f14a406580c7014e009a15ac52705691e2e4068b62897f0b844e78b6e85c32d8c067828704fe1e2c00880b916be12fa008c01700222dc423082e08f170a0c13c8b630f16279a31fc455130e23521f0c63f1d5e3aea1a5c3e11a1e07c438587c106951fee6e6885e8d0b267c398467780a614741c343e187c233e414c870b0f820d2a1f0cb6d16ca08bc1a587c1053233dc342883f0f02) (q (ReplayFast.packedGroup 6 0xb1640e866900aa0b0c0e780ed1246043c4c3845b02b218d429582590eda2dac19c881d0cd2015416181cf01da248c087898708b6056431a852b058a096219cc6ef16de0e3444a42c5814a2db20e7c83f067204543448b6b039e0b141978b6c858b0ce44c3845b0586015407588a316e62dbc4768513081e234c3b687cd1096128a0e7c987071a207422d805510d6073c59c8413022607e40ac8757042e0934400863712f611dc43a85e513620b144208937030618e20e7c98708b619a440e868f0dfe103c5da89230226073a435c98706720e34435881d0cd22dac02182c300aa03ac451820b16e62dbc21c88ed0a26234c555854b0d220c54294828e87ef10e4348411590d6261c22d82c300aa22dc08a88a902b22dbc5b68635086a14ac452825907ee007426589c70a22187c1ad48a596da10d44c3881d0f9a212c49883c3012a09344dc476d821e1db40e7484b930e207442587cc86730ce441f445b827204dc1f64339867222dc5b584fb103a19a402182c300aa116c21a8b6c88b72294100845b0ac12296161805506fe2db222dc089126222c408d433996d6261c334881d114a2dbc1a9845b0672171c0db868f124603745da88be88b7261c1c68b6b09f62074334804300aa082c46482010872116c5b648c9858601541bf8b6c917f043c0e74439858602244988439116304c43cf48a5930e0e3444a8b6a9147261c1c6889516d5010e01f8043124522565b68311106d099e4d08266912704dc0e740ed81da26a2448c25d17ca0962038cb71139201c22f3c8cb0bcd218e0d388628ed71dac313486b966e218e0d0840e839f073c12c46af96da0c4421a8836863f26341618055063e1abc35c812f094702e4109437f834a0dfa250c4a109460a1a42fcb6d043e187a400c51310022aba42dcb6f0b2a118c257461b8a522a9c050420d96ca2c1c119820d0c3617a23b1c8ab0ec515064e48540909f23bc574402b8a2200aa425c12f119912464fc886b092109e63278a2904f120d630a87f11e460b5c16582788faf13dc2eb443796de112421b47d58eae2a0a201c8b7076e100c4b746bd96da0d0c39a43c3803a0f0a054c19301521af21f6c81d07d91e863d08b6486a3113c1a847c7858609545b144cb856e132a14fc5b9053d1f065b485cb0c7518867528504867b1a4431041bd867a06f419947b791e623bc2b544ab96de129c5f484aa8e4b171c4b745eb95662a4a175cb5f0bd6168439282ea8f6714840298431109d11c627d847086e30dc409088068e1b1654386477f959e2dac2ab8b6c8eab2db41a1867e8e531c64223472389221c667578eb68e1703040ce44ed8e1613b45b2878104420d4a385cb630e161be41d889810e751c2e5b284f3089e0ec45b189810e751b7e1fe880503550f762cc83a707b91b565b885990f6d13b65b7859d0a2a2d8a214c5c9089e13b21c8cb6d072e10a41c846538f02088418d8b648c8b23bc479818886cf1f5c1b387d48c7b085c22e461f8a52025c1c545e18c3e178213ac781058609d214cc2991192364c168463b96d2033c15b828886fb0a944108aab06f90a1e1438b628c5b2d9418b85508c432084405461b854a200a2c9c99b15f212622c4c5890b26222a300c43116da2d8c54287348b9b2d8c02982b7012d10be217839f0b8916ee3fa8c5881b7245406d4591933e25fc4bd442f96da0cbc217409b8fa2026c488454796da160c33f454195ee23bc47f453f96da0c4458043ef930219fa1f2c69107ca0fac55a401391ae004c1f7869085572d8c15b82aa8a671654188850c8a5f22dc4c0890f11e6238c2ca88a48a4f261c29741478cce051c4c1871687cf0b4461f415182ee128c621819c80272d8c46b801307ca0f9c34841498292054444b425580a6095228bc87d1306171220cc4190e3d145646f8b6e83e307c44648d9313f50a3643e8b07051a2e0219dc00b045a18bc3f3833a89eb22c43e344bb8dbe2daa248ced31225115e7698934888f3b4c32244279da224d21f0c8bf07c1109645f8ebc883720d41f0422d845a3772005c22d00150f064498dd885330a642a343bd853218820f8c1f10a8d0e9625d851486ab0e9c43141af835e106a1a4c1a50691093e5dc8b6d049e05dc10f408381062d8a1a8c3310e450cce22384f4865b0d545b241b1863a06c2189c8ef10a90b961de8b6285830b945b842b3912a2da2134c5270e3101c60388b7084cf0d445af4195865a0652132c3a71095091e581893c837f115c28b40c1866603020d9c26516e100c6065833d037e00c20d7c8f7092103a61898b5e81cb03a4072415b91ca16420a6c1b302b50336066814d19f20a64310822d0e1618ec3e084270c022ab20a6cb43019a33e414c8621045a1ecc0d7814d084d06be0668cf90532188411687b30c762ab40a68600819b03345b8824704ce2db40d785c9001a194c2338ad916c5099e12380cd04ce3a6c5b182c1115a2dc42e58d9304d20acc3898b708567378c44882b31b2609a44488de316e2172c3a8853f0e2218f437c8b6f0f6618b416685d906e50ace11786050c5a0aca160cb630582099c74d898d115a25c440e88090eae1d6410b42c19a1e07c4160870316d90b066c982690f66377431d87e70b762ab2159c5d90599091e3bc83f7084906de2e38b32829b364c5b18d0f10a22d62066cd9304d2) (ReplayFast.packedGroup 6 0xe9c2c98a9711de01f429284590152260c08f40df968a2a2c08980df01e216ac4c18b0c82df1a4405340df831a05bc15482630c462ae2054c1a508e1020654b83730df201f41d38189151614a433680550e0a09cc54b89830aea074c087876b04b5003e040800f015220742ca83a7039e01f44ca845b0ef2218410980df033609f413681af0d522fb20e7c081074e003c02a8b6b01be1e043c384970e0906be4ca8669039e266c2d085590bfa21dc597817d0a6d066e1b983bb031219b437c899b082e286461340df81020e9c00785950cd202a440e80550ba6084c03a819b04fa08ac136827f130e116c305830708c6094c4cd80df10fe157422989c700861ec20cdc00f01020e9c1098055092e1c120b5c5d516d902063bc80a9085e22241db800f103a015425185d3116e0adc1f1407d80fa2db203ac0750101045654588110b89003e5b7800f02d6120c5b687790336265422d80a9035e04545f68b71115a104c3c487790f9e10bc576811307d203f403b854c82d72db4120800f0ef2066c4ca845b16de02a440e85d30c2e0254359816b0ea509063bc819b015204520b5c5f5085e2bb408983e90267085c36f4115915a128a085c34b1d4501ee4e682e0801f2dbc054881d0216003c5b6807b01521c4c430400f83362dbc054881d093e0454054800f16da01ec2e58860822b2dc40b587870a29042e5b8811504ee1e1c47a84f281fb085c582407b833602a425083ed0e06127a016c2b1053600741108294801f2db403d851d0336265422d8b6f0152207402a800f005a066c5b78241055a2dc420983f6805b1c0c1f6842b0316051435685d30f021e1c1608b71165611b45f6809110fa2c1c42b83dc801f2db403d819b132a116c5b780a9103a127c2be84a1001e1bc43588bed09da0bac20885d2801f153c0168787001d01ee5b780a9103a15fc0548b6d088a1c0c1f68b6f0336265422d881d0b320efc1d388ad0e261e9c2e98787165612645f6899b082e03f40858c2702662854087807b123911160548b6f0336265422d881d093e15f42c786f10d622fb41758b710f0e277422288128b1f02a440e854f0ef115fe5b8878713ba204c4ed81130eae227a1f6c42f07d911163ab85c285d7127c2508669103a16641df83bb0f4e1e1c57d844511de204c2b1851311060baa250c8ad094115c62f0870e8a9f2db41b7801d0ba515364d3854c85db070c28f82ed0f5d04ce40e813316ed153636286848a2b1d5c40944f38a26204a26fc1a1034e0872208c78716e10ed60c583b486a306941a84291884e0a421dfc78112bd071e4e381c683370efc5b8819b16da19a43bc8b6b0152207457688610f56044c20882851245104609b8890877f2dbc1df878706a50efe054819b0f0e20741df8b6d16d60cbc215841089472bb408984a1885e255a194c32915f2263a245c5510ac90bb64628592833702a4217881d16da066c2e9821d0f0a044c176419b815210bc1f6801d0916132c0cd884a87db22244c386bb0d8a0fb42fa810f11a9122e05486d0885f1e0c3ab8aec815302a43bc44138686171c5a94197832e2c420cec0a90ef102362bf808d03390c862c4832087ef263422d887d160e238c51782f3152e1e8a1f1c4a115990f465b683430c010dfe3c985d086732a5c23b8a8282e314a40fa84df07c605c40154241915a090218fc6910afe2a12187caf909150c261db843111f10b16751818284f327fc1e84097952e2db420b85290a9a025c0e08925085e0e2212cc09f0e95093e7578ea510d21ca475b84571e16193456a827884632dbc2ce8514815f024c2b88047015d04c65b6813116dd084e4778854839f165422485ec826319fc25c821e82370224098811a8337043c4494183884a1c8a0b5cb71113e09da0acc20102d5045647b827681db05340d840df8b2a0c3c37a40a981da22b407689870cd2015408a80a911e6073c5508971076e10340fc824d046102a641f886301da261c161881d00aa0e34184898708b619a4076811502b218dc4d8837f130e0e3402a82c3058a032412c845b0cd203b408a81590c6e26c4431881d0426066c4b4843901be2db406481cb0eae087c054867f06722dba06fc24f16de060c1618c450a76025406f831e830706ac3a588710c72060c490437f90fa2a5c1328b05145a066c0c1892b0c710c265b88353167e13cc5298b6f118a24ec37c843906120f3a18fc9310af9093e5b6824f0ed1084e4c3838d0192218c4bd88e311da23c410b85130396103c46082130a220c7c19cc85f13590c7e5b783cf0b2a112418442c581da19a408a881d18ce03ac4ab88ed0a26153a12cc987071a19a4076811510c60b0c40e805504b20b1412c8987071a015416180ed0cd20454431881d063e10e435e431f89ee113c2e38987071a03244bd821703961a9c5b642c590fa2a5c1328b0508721af2132cb0711e2085c23b8a5084b303b43348115103a255c3ab854e822b20740898613063e103a076c98701da23cc08a86b90d9e1b0c2fc83ed021e0994118411581da2dac02a8259022a1e5c47982c3103a0e9c5b68b0113be0dfc21a830507ed09660768aa10d11073e479897a81db2dac4c381cf01da1ae436183ed0afa0934087841d0b1e2352076c1cf130e116c33482c3103a01540768923021e056431a852b04b20b1408a80a516d9))) (q (ReplayFast.packedGroup 6 0xa0c7578e9b15e608540068eeb0152005c3578f8b0aae2d7c0668cf9077a1fd40178c5902760a0c7578e9b15e608541098fd91f5a00344e380a9002a0c2c0d8889904360d6c085421f9042168a059c8e301de14f44e38b250a7606bc51f8a8315022a3c55986c70a6a0bec52387e50c6502a667c83bd0aa21fd45af802f18b204ec7578e9b15e627e477f8f0b0c9a084c7ec8fad10a2343c6f189c70882146c0598e0f015237345ca83cb1de62b546bf826b04a505ae2a58690827708b43fd85d882732db45b78595074e05ac21584b906222c9c10f413196da2dbc2998130826f2db45b785330972151a07cc07d01f22dbc35740f996d62a5c4c188ad0cf615d408780f50d4a096c31384e104b903d65b588ad152e19ec08789830aea2db412f86350a56096c3a880a508d61892006c1a3001903be40f8a950801020654b8983158d01f603e8b6b16be03bc07a80f9000f04ec09b8b6d010218a409c8b0700aa1de426a80070a7a115441f824110921a6410b88750f22056c124826316da2124314853d042e09043c8824902b621d4000883f027604dc04087790d32115409c800709aa271c01f8b0700aa21641d38285065e10543f7838703a62d2440f85290b321ec41c08a45148e15345ed42638416066c28e81ce8337085c4e3803f11aa082c4be8985134e073c1dc861b0f6212545a340f980fa2dac5b786ae81eb2d7c03e80ef04e63eb45af807d16d6033474d86051c1e33e41de802f1a1e16ec11680ef0272348c09d8137010235fc1e0854518ca106c0cd8da701ea03e43bf89cf1fb22db47578af3042a1abc7c587031bc628c47518b951d6e115c6c9818707e63bd4786864d15aa094c1318f2884e706945b584fb027604dc040803f160e1de45b681910662147402780b5086a0ebc4a782af0cd60cf2131c32f177d094e51484c701b6275c77587f0833701f45b586af16dd03be1318b5f0336181403e8b6b00aa14f45b682530a7606bc51f890f043a0b0c498853b035e271c07783d511320a3a129cb5f00fa066c13189cf1fb214f44e384410c0a3bac02a8eff015228fc74d8b5f0c0a383c67c83bd0fea00bc62c822d1a1e2144129854518ca3abc5798b6b16da155c4fc8f0b0e0628c45ca8681019a106c1e2864d1bc61abc2a88d9301de3eb45ae8d7f030e0fcc5f982d7098e2b146e681e881df2db43028b010d0e2374124808f016a00a43e3821c8153383c67c87f51a1e2d7c42883bd005e31643bc825316da1c0c5188b951de63a6c116854518ca3abc5798b6b0aae27e4066841b078a3bfc785864d1bc61abc7c58435007e072407785f5032202540548d931f5a24c46bf818705860fcc34c84df106a00347bc826d969206c2131c07d16d62dbc357425393fe364c27f419b83362d7c03e8b6b0225090622a837883a7137c10e85d30a2600a443a824906fa142c5b0411396da271c01f8b0700aa1de422a883f09aa2d0c29e88490d32074c105899f134e1b14120802d0fde0a5c551881f0226144c01483b910ea09243d881cf168e12544b14241907e1de44e38b0709061acc22987530fca1f7c43d850f1172200c50841d38ef220fc34c8b4309aa11545b689c7007e2c1c197828508561fbc14b8c230a2600a40008875110610541be8b490d221ebc5ce419b83362dbc03e8b6b00aa2db425c810996da14843828311039e082c22a89b50ef22d7c41f869909aa2db4290870506220a5c15d81d316da0c44290859516be00fc45b810909820f243b0839505be254a0e9c20b076e21945ec8324839f2db41db89c110c9066e04f819b035e238c5af807d16d62db44d287790a7a0a5c51f828512dd06be4da883083372dbc471809f00fa2dac3bc8b5f107e1a6426a8b6d0a42269401f80550c0a0a5c3b081130eae26d447c8309111a0c04197806b0369020654c808083231a1c46e418d803a1a320c4ca990ded052e22c84088293137c41040f18226287203ec87d00fa2dbc0788b6d138e2a5c02a89830e2222b442285850faa044c10b813d04ba18d4295825b145606241ce8641065e319a078c0f1027b21f44c1813c81e303c403e8b6f16da05245af8b6d01e21eec3814149829216644c1887d160e051c5f6871d10ae23cc47683db012211b40e28a971201052622784130762319a0a3c87d160e2a5c3d1898310fa0ec420489e5152e052a078c87d00fa2dbc5af8b6d130604f4078844f08ce11a45f6877910fa2c1c0a3848302921acc3a1894b011e1f1a078c87d16da02944c1813d01e2043c12d862709c2097209ec13d026e2a5c0c4c8ad11a105be4c187f281e310244f28a970cf5037e3bc86750fc60d9a03ec07d01be2a5c2ca816f0b2e03c20b7c8ad022621e454186f90f6d03c6456898306721d5c46a40df80fa19146334007902a20e43ef8006818b044c409408190361d4437d407d810201f4224837313a224a2054c90b10d901f604080a906e61be42ca83a70b261f0c3938a97031201f4541811305c6165c2b1892d168102a63bc830e81032d7c02a807d01020e9c2ca8ae713a22a5c29288ef032212142248213095e09242cb8563074a11241d38191090a16543cc84ad02ee02fc21b8493091a2b9c36e81a501520d24062807902dd020604089d110861e1c2ca83a70b26213c50f8a970f8623bc03e8b1701be02044e8887d0b2a) (q (ReplayFast.packedGroup 6 0x2ad4079850112a101c614d81ad16a206c2021c0f516da005421a83c300a600744568b710b72172c2e0802716be04b409582b7034226dc02188f318cd010e5b885790b0e15bc37c8071060a0fac2f84027903a2db421a8053002a00743ca808f056e06841e180f516e2212c2f080a3056a009c07a8b71002a2db400e80a3086a014c3ca80950ef209341e1884b115a18643098aa107d2032409780710086181407b874f0841010e002830512ae1d4c02185af0aa6070a064c8ad0ef20934425861307d201dc30c8789103a1e7c133849d15662c8c4d68219014d009e5b581ad0a1206c44f486a3045205743cf80270ae6075409a82071659029e09981c281472db421a80150786212c2f08053003a1e540478095056e14440d080f516e217042e585b904e21c3c1f28691000a0c140218b6b035a09b2021c8ad0c32184c550875312ae17c446287be802b1de400a80a7103a2db421a805301ea2dc4131840f10c6221c4c387590586085c0108b6b115a03f4633843910fa025a010c2630ef2103c3ac8217110e0b0c4c388630cd2207421a8053008604541318779081e1d6410b88870586261c431881d086a014c28481210446032401089e9036205740ac868b0382022421c8a851332028a090c669103a010c1318779081e1d6410b8253111222dc45984391846200434887b50bcd045608a8b0703ca271c1318779081e1d6410b82c3130e19a440e88b3137229bc400844b126602540e1893101b90456129897b004210e4348831510461192053c0f516e22dbc098867f116e097a00acb6d00a6029c00a805f014e005470787f51afe2db407a8fd90aae1abc7c58d931d5e230c68781f1045a1f9c632820f13fe28c4543833b050608542208f7916be214467c85511bc63eb477f81871d4a21a475b84571e16192c34082cb0caa1b2c7d28f9512920b5c5f98dcd172d017e4e38b0716d6309c43e8a970a7a1de407788ad1306161442287fd022a1d143ac81a7142a284c5f682170da619bc1b3401583ce383c02f80a70fea35fc68781f1041e27fc5188de316be214467c8d93030e21a477f8eaf118608b43f38c65150e3a6475180151e161a0419d82830e52192c5b58983115a2db40298435017604843bc80f51fb23eb42c289c7152e21f43fe80ef0e8a069c00b8115012e0b0c3598095137604a40ee81e91f16093c6f18cf90aa23734125424f97e60b5c26380db05a63bac30641e98ec204720f3c05f014e068e3b78b6a80bf029c7578d7f1186343c0f8822d0fce383c63287f5041e27fc5188a8716be214467c833b05062db421a80530ef215446f180f51fb23eb477f85570d5e08547c58dcd187e2c2c75288691d6e115c785864b0d02068c6c9824b17e60b5c26380db13ae3ca405d802102421a442c28b07034e017a0d1ceaf1c1e15446f18fad1dfe3a6c1f98eeb17e60b5c26380db1b2607a201cc39b0071029e7578d7f1186343c0f8822d0fce383c63287f5041e27fc5188a8716be214467c833b05062db421a80531bc603d47ec8b711f5a3bfc5b78f8d026209cc29083110cfe3ca45b58389116e260c1278b6f0cfe22dc5b6843500a61484188838901ea2dc45af827316d6165425c847d02e6029c0d181e705be17dc4038274814f2dbc5b680f516e2165423e81730a4203e421a805306220e2433f8b5f04e612e445b8b6b086a2a5c2408489002e029c1b8862b075a252a127cf79152e1d1400b83a10eba093c6c9818684eb2a5c00b427396de14cc2ca83110a4212e421a8053063a00341c9846305be129430342638f061d5c207425f881e1d5c129425d8a06147a0a4c83f0ef205243f7425b938e2c1c1ba899684a7103c5b98759042d087e5838669103a103c4c3879f0eae1d6406e863d029e057c5e041db9f3a3e7c49f895d14c61f8c33386730ad21bb42e741cf87ea13643e2416b807e14241778a3280430c14010413d862214841c38a3b146d04ee18e84031475044e0b5880a821f144c10e410b86ba0b7a082cb6f089a0caa07ac0f5042501c60d084cb00a610d415b880d00e210ea07ac0f5026222f207ccb6f0892148a07acb6f0d5e2b245b540f196b60daa01ac29b034200d444783351219030e14d803f03b502ce40a86648153176c44d83e480fb2d7c5b5841d007e00943e540718a522fda02fcb5f01761074284803f0f1a2034082405d8eae17cc4f889b516d6073c4b74007800e2dc43c3868880b72dc43c3828080ab2dc458d8070802f145c5b540159d3218242828456800f2db4003801500fa015428e81a50185001e0038a9700fa00545b680f9138e2d7c45680f10b0a1f5400b818b0d4200042cb8512802f22b457e4007802e2dac003401796da00543818b5e802b005c07c8483002a2dac54b853d16da271c456805b16d62c1c09e867b046e043c2098afc80b700545b5801701f2271c4568077152e03c441f853d01de153407e402f9316091a00bc0f5002b0054003c0f916be001c089401596da2d7c00a832f177d005603e8b5f16da003401f80f90a7a015400a84fb034a237420483310a3a15540e48a3f0456017402d805f138e1e0400b88e3035e25c413a8526802f072428683db12d609544dd824908660b0c0148201043d005607c80b30ede3ca45b680f900fa01543578f8b0aae2d7c0668cf9077a1fd40178c590276) (ReplayFast.packedGroup 6 0x12aa06dc0f516e22dbc2ca8b6d062214844568a9710fa319c10588ed04ca0edc2898a1d00461be40b988250a45032607a8b71000604c2061cb0708aa165441f87790a0e10bc5768097130e079451f87590a260e9c42682850e8a11dc43a83c7097502ae00a80a7907e1de45af8aed0eb210bc40e8b07130e19a40f28217047603740bc81c2801b029c00a883f0ef2000c5b780f516e22db425c800d0d321a6c2ca83110a42115404b80ab003a17042dc827b018603d45b880ab0b7217045b6801d002a029c04b8071160e03bc22a883f0ef2000c5b7800d0d321a6c2ca83110a4222b44c18a9710fa319c1058927189223b413289a7133e214c036851307ca1b1c50e81d90df224bc2918a5d1551030e5b5803f0212014402582df00da030c45b8a3f136a0e442698ad7038205fc06484aa818700fc00e8b6f0622148410583b7114e214c1f289510186134c0da40c989861eb2061c31d069e2c3a055c015014e20fc3bc800316de03d45b88b6d0972003434c869b0b2a0c442908297004e12fc3ab820b0132085c1db82050402017402881df05be209425540a7802a20fc3bc800316de03d45b88b6d001a1a6434d859508560e9c42685b70b9616fc433870d07ca009c3ab809988aa2c1c25f81ab08ee21d4078803f00822b0c33d400d81ea00345b8407196da03d45b8800316de165422484a9086e148407c8311002a20fc3bc869b0132005407a8b7100e222b400a883f0ef21a6c5b680f516e2000c5b78595089212a421b852101f20c444c18927001a1a6400c87ed104a1c6c1d1407180e2003204cc0990d3201c400c87ed115a260c49388250e361aaa04cc0f516de2db45b88595089212a429080f9062212e4088837314be04e2038cb6b002a20fc3bc869b16da03d45b8800316de148407c869909122d1a006cb5f0222172c283400381ea2dc4038800d16da029c5b582851e5203342ab8e9b000602646bf88c31fb23eb47578643045e08b43f380a315e6085477586af04363a8c1a58604814f00540388099001a120c5b680f516e22a5c4568bed0ede21f44c182850e81000e03880a716d603345b685571d36003407a8b710b963ca413d80150536026422089c71ef206842a88de31afe230c3fa8fd91f5a3bfc04b8cf91d5e0a643218d93010608b416880030fce27fc6f6856515e60854323864f1dd627e47858f211452252432b86cb1f4a3e547c586ae814f003407a8b710b9602ac00a407180e20052051c5d90c0902660538f29001a0684051829b003200542a88de31afe230c3fa8b6d01ea3f645b88fad1dfe026414c8eaf045a1f9c0558b6b1d36155c06680c31dd6190c6e689ab078a375c3238ded1b2615941688af3187e27e43f48f0b172a3c847798a291e0e131c78e89d701b63e2c35740ab88aa20fc3bc88ad1306319c10588ed134e267c28988090d8e0c9c40f8a910eee2bfc5be8b130fb21ce446a87490a3e0fc40f640a7801a028c5b68015090603d45b8828516d611544568983138e14f43a2858508a61d6423780a6814701c400a4099907e33e42178cf708aa025c51f85cb050a062c5b5898308aa20fc3bc881d06be10bc33484e50eb2144c10b83e9100a0c0c12e4097907e0d7c217863e80e32d7c1af8759107e10bc40e877908aa1e7c10b8987136a144c1f486e512f620143a986b50d65010e34080431e15017e77f864b1e163bac16240438e32115a013c7590bfd003600a8779001a069c14b400d801a005446387790fde0a5c34e881f0eb22d7c00a883f0ef21a6429e89c716da014c22a8b0700be09044248027005221d4124819b11320cbc05d841d080e1c1a006ce0f1afe230c00a88c719f20a6411687e718ca0cec5af883f0ef215446f187f516da03d47ec8b711f5a3bfc3f7829709aa1a6440f87570eb2364c00c82d113fe28c41f0800d004e0052006cb6b1d36155c284800d007e2d447518eeb0bae06c46e684250e52060c4d580b50a6630fc78586471f162c2c790850518a23bcc7838f1d05ae131c06d89d71e520cbc20e8566804f22b441f8455042e03f41f48591134e1b3403b8730802b2db40298435002a007415b87950a22023c013803581ea2dc45b7859516da0c4429084b9034210d401a8b6f115203d45b88b6d0622148425c81a1086a014c0218311086a06b4510831d06ae0e4a021c98310fa2a5c5b785c507120e7c41e403596d606b4510831d10b60b7c055809908fd009e013853d16da10d40298015003a1e5404a82b70a2206841e18d7f1186343c0f8822d0fce002c2a88de30c621de43fa80f51fb22dc47d685f500be28fc2ab8d9313f627fc6f6848b059a00d46bf88c31a1e07c411687e7001615446f186310fea009c4e38b6d00a600546c989fb13fe37b424582cd00be155c2208f79056e068407a8fd916e23eb477f85cb04e23ca40418eaf05061abc0018f8b0ede3a6c57982150c8e193c32a86cb1f4a3e544a48a291e423c2c2138b950fd2373461f40359b9a30fc3f483e1006a260c43e80970edd00d674d8ea3084a1ca402181a1056e2c1c21a8053006a0cbc5af832d103a19a40af861f1869010e79486af172a0a42013c0f516da005421a83c300a600743ca8b710342023c0138b5f00e22dac02181a30c0a2dc415b82b5025a10d40298795011e06841d38603083e1d3c5bc868f0832)))) (q (q (ReplayFast.packedGroup 6 0x645b7848316d6260c01080438b622daa017c00316d600845b780350ef201fa014c779107e1a62010cb71003200840178b6d08aa000c0d2803509ee00fc149883f0ef21f5c28e8351066216f42da802902920a5c1e48699130626242a18c2b0d06081c2b08a7f0a2629f45a3887f113a1c942f283971116121c24782490bba0c8c03283d8805f000c5b8841316d9008600c8b6b0042260c014c4550ef20a5c01387648043000c5b8841316d9006601a801916e22dbc038802116da000c28e805303220cc44e3853d039202d40478a3f04aa082c33881bb005100665b68b6b0032260c3bc807116de2a8c5b5802f10fa2c1c63388ad138e14f454b8aeb11e223b410585c50ec6061455983b88033383c6bf88c30016343c0f8822d0c5e3a641bb80350e061f9c632841b1bc610d4001805316d600843bc855100e23ca44288f8b034a1fd47ec8eff0fae319c03d8d9311e223b451889fb0a2637347518c3f081e0d8433884250e522c2c67c80191262017c304826b135602240218bf3099e28a44eb84c7122a19547ca8eeb05a900865b6803501022dac0668e9b1c1e35fc4618d0f03e208b438187e718ca106c03b807116e2378c5b7855708823de479488510fea3f6477f807b1462364c7518425042a017c3278993008628a44a4826f13ae2fcc5b58d0f0fea35fc707802107e633e40c3408196da01dc43e877916de000c0d280350a3a014c21a808b007e13ec19889c7115a2a5c2c5891709ae2f54100839d0d220b9c04080890dfa26ca045c03500062dbc03b877900ff21f44c184dd115a2a5c3a28bed1892199c3f1820c80f707c44ff8d9313f501de001803516e21de427184e900fe2dac03b843516d901de03b80b50cb206945b6807b03620b0c34c8b5080ef00d400182af00ed01fe038800309d2138c01a807f086a2db203fcc6711e223b4289867100f72db403b805315a101de0d287d709ee2db433b830b00a60c141c5869112ee1c540ae874280e32dbc0388b71000600d40db81a5160e14f43bc80bb16d622b403b84750eb201fa03bc2c307a101c60018b7108262db2036cb071266114c16c4035800600d45b7806d0a7e2daa036cb6d16be00d4038800316de26340364071806a2dc4001813680db19fc4778548806b00d45b6405d96be19a44c6805d0e2e053c229406984ce1bca02ecb5f170219a403d82c6806b2d7c00181a50ef2218416182e504121f8410f4003800603d45b6805d00d22dc45b78595062200745a186d10586014c21a8c430a2200d2034c05d00062db44e3801d07961b44029843503f217d202ec0030ef2206c5da404b933e25fc4b940439dfe010a012c599044e08d44d740158f1607ec006c2050095000e006800316da03d45b8877908aa135441f8015003a0884053802d0e261a64012855b075a0ebc479858118ce2dac01f870b0182072c34a8355147e17f44d3899f160e03bc49389890f3617a4038825a804b0034001801501ea2dc45b680a70e26025c41f87790d320ac400e84d508aa1664036800d16da00944248022804b009407a8b71002a2db4001800d09aa029c01685c104420074158829f107e1de434c871308aa16644e380ef1092082c07189a7133e017412480290d8e0a3c46981cf07722ac445c808b0eee01a2036cb6f0462160425c8521062205ec23081ff0956036c5b5803f0e16027403680910382035c1ed407195621dda034cb1312b218ca02ec3df07ae01a411f83e503f5012e1f2808a804b0034001801501ea2dc405387130ede2daa00ac00d09aa11543bc800316da03d45b888c70fde0a5c013869d16be0a9440f8757136a144c10b8001004600541d383af13e22dac0128217074e27c45b5803f0416269c493897d07d22c1c43a8791077209243d8819b00a2042a012cb6f09720c7409e401596da003422a8779052e26d401187570fde0a944638b5f004e135407a8b7100061664025800d118e11543bc82970a261d5c0138217136a1fbc40f82a516be1a7441f80f516e2000c2cc8b6d07d200545b5803f00ba00344638b5f002a2dac01f8455004e0fa43bc883f01ea2dc4001859916da10ac01281d280bb25c44b7897d076e269c58381d310ea1e441dc82490f620d7409d404b96de1484188817b07ea12ac467809880470edc215820a802b003422a802707d21de414b85130eae085c4da87ef103e1a7407a8b71000616645b680fd0ac621c42bb859100ee269c3ee8aff16fa2564572400d96da000c3818b5f103a0dbc3cf801d057a10d402980f516e21de443088630f9202bc2fa89b91541000e00a883f0ef202ac34c800d0d3601c47bc80f516e2000c5b7859516da0c4429084b91f1a35fc4618fd91f5a3bfc22a80c319f20a6411687e701923ca4757805d003a3bac0118557019a00fc084864300a2012c1e282df00da132406d8e9b013a26ac323864f09a225245148f211e1627e457980a2804703bc22a8595107e1de45b588ad13062a5c43e8c670416249c2e288ed134e229c1228513012a1f6c0bf802280bb00540648f291afe230c07a8b7116da000c5b780710156030c67c8299045a03bc0068f790622148425c8f8d0ef215446f187f51fb23eb470782970d3a009c25f833b0eae364c10b820b15fa0b4402e83b7134e2dac74d89ff00a2290416f870d03b502765b78173013a) (q (ReplayFast.packedGroup 6 0x16a00cc02716da1c0400c81a50a3a0d0c0018033160e10c402980370006009c5b684310e0200640c581a5068600cc5838459102e114427e8b6b1306091c0b2891715b222b42e28031128e05ba018c77908be236c3968167140a29f40598030806f2dbc592852d01be00d45b58983122e2a5c56087a30e4e117c2ef85ad0c1e0b8c3998661024500d60c5840908d210f2019cb71163a02c2018c163108223f2013c0270006238c63340278006009c01886af16d500c60128b6e804f009c3578b6a804f2dbc29e8003004e14ec51f4027804e30d45b6800316d6014c105890f0ce2269453383d5126100be39385e8805b05cc143402796d6009c5b78b6d00a60cc4128402796d62db4198851d0006069401f84fb00a614f401382a5103a2084471853b147e013c348896f0ebe26944c480ff00c206bc3388526804f000c012800316da2dac29e877900a613ec0d283310a3a20241bf853b147e013c48786710875009629d81ae8033000c209805a801f2074072819d0189003619f8345011900165af89870f990006001832f0f6619742908053103a21840c9859f0586069c2898177079e000418f400380060014006845916e21e1c37c831a801b003457d8b6f000a1be447788fe801b003c5a1800500062dc4006801916da119c23489e7056e06e428e833104aa10d40298089011e11b401885cd127100665b8800f16de0014001844f070a2daa007cb71001e00645b6800d000606e414d809b007e1f44002846708d202f45f5851d06621c2c51283af045601e436c82db03c625aa00cc0a70031003e5838b6d001a009414d800500062dc42338469017a113c5b58019107e1de40dc8beb16de003c37c802d0066120c0e483af045601e4013802f102a1ffc05b88af07fa06ac4398b6b152e2174575874115661b6a017cb6b107e1de445688130eb20052013c453046e2af42778c1f03ae1b241764025800a000c5b8844f00322d7c5b7881d16d60bfc01d4019801a000c0028b7108ce11a415b89e7003200945b6401996e20034002800308ce2fac00c8ad909ce196200ccb0716be00140018b71089e1e845b78b6b16be263454b873d115a050a002c02f000600142048b6c800b0064017800313ca2dac4378003000a2dbc3aa401d91de2e0200ccb71000a000c09b4005800600bc002840916d9001600e80050f0e0d4c013800d04422db40138b6b001a00bc00c818d152e0bfc371402796d6006457c898f12062414241853d0a2613d4194401d805e000c00e840916d900765b8802f003200340018b6b003a08840a38b6c803b2dac4c18003005e001424189e50032010a002c02f000600142048b6c800b000c00681b9005e015415b800501721814114822b004d00165b58005000600bc4f28b5f131a2db45b58af90032003400e8a9709961e940a18068800b000c00681b9005e0adc0028b5f01722dc430282290456009e5b68435004e160c39a4005805e000c002840916d9001601a8003001a00bc4f28b6b131a0e340028b710006003415b827f045208ac01b400582aa1814002801d16d900ee02e879e800b1de43d0881916d6003415b800303722db428e8a9700a609540a1851107a6070c1c4800505ca00ec155403796da147402982550b060f4c1c34035800600bc01a840916d900d60068003005e27945b88aa10ad608ac114827f056e06e45b5898d071a018c39a858316d900be001800d0b9222f2010c04d030100660018037001a00645b5840b16d9006601b801900062db439d88b7068621ba00cc00300be2dbc28c8037001a06e45b885950042000c0068035006e00645b6402196d606f419983370dea146c01782de803321f45b880a50032260c010405f806e000c0068065001a000c2a08055006e00d402f80a516d901965b5840b16d9017e4c1801910fa2db4010c4f7152e1cec0108c490682041c28d84930ae500de00680030b922cf40d9403596be00340018779160e00d44c385c9167a2dc418d89ef042100d62f1849f16d6102c5b6402f96de04142448156804f10d40298126804b095404780368047023c12a4021837214741a38428803322b45b5840b16d9004e4628595167d0036009800d0f0e274418d40138042000c00c801302962db2010c00d16d62b2400180130ea90066001801309d219fa009c00d04262dba006c00d000602945b6400d8006003429f8b6d000600340098b7116d62a5c21a805306222dac22c85950a3221f41c383f902ee12e425889c7149a1d9a009c0350026000c5b8800d062211642ca8519034a13dc36e83f902ee05742588715096e1a44044852e8027004c5b6401596d6165c43e8b0713062a5c23b8265023d004e5b8800d0006004c47983ee802716544a28435006a000c0b68053062216d42de85950a32069409b8389028a054406a8012801b00d4006802116de006400181a5160e1de422a853d004e00a414b81ab122229cc43a849a801f003c003400d96da2dac4568b71005e017c15f80030b322dac4c1802116de00d40118927002a010c0e686f916d6260c43e81a507522a5c26d8bd5008217f42c5869304020a8c006401596d6260c5b889270046000c2cc887d160e069401a8a970ad62b042d387270a62010c27c81cd002a07140c58afc802b089c1128599004a26bc15a82350472005202fcb6b115a) (ReplayFast.packedGroup 6 0x2d7c0ee89ab0dca0584039408596be05e45cf4081960e271c0e1806d10f622e44a6891880772d7c4c3879f01d20a942b840398f02140a00ccf7908820062019c8970f5e07ba018cb5f105a17ba016c2ff07e5006632a8030801f01fc4fc87751452131c61e8c331e0e2764130865b0032003c15c401f84c2196c00c823d001f003c04080390075006e41480a080273c1c04280290036007c51484c9162a00b4009808100650216783802914522c5432d8019047a003c040803b0fee31543f5404181f604340204035877a00d45b1403b9f4e00ea009cfa5002502067d2803a80ff3a9421240199f5a0062013c447004d01f61e2802680f7111c324407993fe1512027c6e5009d01860308b68809b1724026402f805e2d9203bcb9116c900de54e803680eb17341e7862b0725018e0318b5e80e32d7c4c388e301ba17ea035cb6f002a1abc5b1406992560b7202ec8b5130e28fc32f863c809b1164026401180220172033cb5f130e2d9433489970f3e0374167406596c614843b0805280c71844390404d86620d32010c0cb004100be33188a0802f2d8c6c98062802b2dac4568b6516be00543c0866916d62654583887d152e2e0438b80170e8a07cc10b817d0ea600ba01cc04d0071018e3fa83e6802b00545b2401d93ce049200ac01516e22d7c00e8b6a80b714d402d4061856e22ec144405d80ba2da200ac01516d9017e1528b810cd212d44768217178a054a02ec9e7056e163202dcaff123d005600a8b6b16be0a345b2401580ba2d9400a85c900be2da200acb65002a017402d8b5e80bf000c5b1405b96d621f458389950cd22a5c456874518ce07cc07589570c8a016c393877b16de284434f85e8802b2d8c5b5887d16be2a5c0f988ad16ca0174209801480bb2d7c5b58b65051a2d7c5b28b6b152e22b400b887d03e61e24583866900be2d9402e8b6916c606843e0405f841603ac4ab818500b61c9c3bd8a8b031e06643bb85e880bb000c5b1405b96d626544e989d5035622ac3ad405988e62954145847280af0684197805101a6021202ac0d90629008e15b80c70045013e0208472809b0dec4f14001800222f2024cb7111f6277402c4043840a08041038203015100c658a8fad006101064d288e3110900fe42389a70bd500ee7d684ea80733de43f5400180020f3201bc985105e16a201ac7f511b100ce007823c806300647d282b909d6003a016c9490cad00a67868f22804f3c2c32540259e163c8a005c00b0c5d00667ec861c80273f640f5400f9fb228d2006c07516e100260fe8b62800f06a40df400180320004004898701de000c4718669103a1de429e8101004a00344c886c7000e268c4ce8422801b14f432e8a3e80130004001805b004e003c389800d16da2c1c4568b6b083a00b40048013152a2a3c53785a510fe087441d8535163d004e001802d013e009c00c8001001a2db445682ad116e016c0078713138e22cc45a8189035e28fc48e8c5b0e4e2b5c50b84b3002600a2016c003004e0064000800d16da22b45b5803f083a2c1c45b800f01760af4016899911c6259445988b5012a24743c781af18b60d842d2879b03a1003601380bb003200044e38b5d16da000c0ad82ad160e003c02d8027001a2dac20e803f065e00a40188407135a30d40d387590a261c1c48e8af10cc20a9404381128063009c00c8001001a2dac197803f083a03bc58380070006016c38989c7156600b404f89ed035e25f4541821d0b4a20ec43f82f90a6a0ee432881970c661ec43ce882a805b0af4218805302e100a65b5832f007e10741da841f0a120d8c5b5832f007e10741b2818b02d6019c03e84790d420a84190400d938e000c54b84170faa2a0c3ac8259057a10c402981f502e205d4006401396d60d740b580be801f000400788490ef2000c33e8001107e1acc3ef87e50032002400382f913d9003e000853d0006003c01380bb003200043bc89c700062db42188053004a2d742c28c3515060d843388b6b0a522aac561838313322a14143832f0d26015c024400f8a7628fa003c9c7151e2ac45454001800e2dbc001801900b6009c3bc81010026172c2838b6d00022dac54b887d001e22b401484770fa900a65b58995160e1d140f282e305e61caa009c01316d62db40184013800e0a340014007804e001c5b78b6d0a420c4455d4007800e009c45b8b6b152e004c5b5887d13063122009c3fb0006001c00987570eb20b8c45b877916d621f454b8b07097a19ec29d80171306144c09181410abe2202009c003000e2dac3dd88b7000e2dac54b8013008219ea009cb6d00a6009c05d8bdd116e1de40038b6b152e2dbc290801707f6004c08e86710059004e4a18102800f009c05d8013005220fc26f80030cfa2db402989a5004e0cbc01f841d16de1484164806b0dc2001c20287610369004e0018779004e2db41978b6f00b602ec21880390f6600c42db85bf00a62dbc290831100260abc1c981c1072e0e640b9871f098a129a018c00300b614ec471802701760cbc20e8b6f0a42062c18c843d0766072c0cf853915b228fc55d82490f22043a015c3c50c91006601380190006171c02d40198006016c018802700320af405d800300662db4056843100a6245c3dd851d00562a143a34033804e0d0c5b64031804e2dac01a8b6c8033009c00180190b8e))) (q (q (ReplayFast.packedGroup 6 0x5a008cc331e0e00a451484c7003e2764043803300361332007c0150a12068401181b106ba05340ae80730d16046c0e082db060a0bc406c8388801b10d400a81ad00a60adc0d08b5f06ba024c216810b13ce010c09286eb007500265838b69012e2dc400385cb16be19a40048069166100265b48b63012e2dc4003800d16da15440118015035a155c68782b7160e01ac4e38f790b963ca42dc85c11b2633dc6bf82d1006a0ef411687f500f2002c7088c65059a06847758b5f1dfe003c21a8b6300a6261c2cc8093135e05d40048243008623cc00d400f9bc6306c18b83e11d5e1abc54384911f1601f4327801318661fe461e8e9b030e2a5c3dc893303ed00365b18b6900d63de404b8b71000e172c7948d9319ee35fc1688035077a08b43fa80790016384463282cd16be3bac00a8ae31dfe2db475782830d5e155c7c58551007e003474d8af313f201f4327801318661fe418b8dcd04f100365af8b0700d6271c4c38669115a1e24613804b0ef9001e00389c700d5001e04b8b6316be19a4007800d16da2da415b8b71167600540d689e900a614240d08b5f130e10d415a808b03620a9c52c857302ba001c14e806f133615e403985e11116046c2bd869103c20c141c4400d812e2dc40068b69002a2db40d6851b1dd638446c98cf71afe0b4401a83bd045a2d8c3fa807918ca068415b8dcd04f218b42a882211bc6005c585807f0aae27e45af878100ee2c1c7bc800b059a0f840138f2900d60c2c00880151e263c54470895500ce0a940414011802210d45b18837002900460158f8b0c9e0064514870918663abc61e400d96be025c5b88b0716c62da40d086691ef2364c67b8d7f05a200d41de822d0fea01e40058e1118ca0b346e682790c5a0f840138f29130e3bac0358a59054a017c06e809b132e3a6c47988e30e5a0b1477f843f00561dd43278a2900323e2c2ca800d0021003e04b8b7116d20054012800f16da022c0d6400f9b9a00545b685571dd6009c5af8ae31dfe364c67b8d7f05a200d41de822d16c61fd403c800b1c2231941668b69012e00b44798025005e15446f18c1b062e0f843348987034200cc4e58f29002e2c2c0074033802a142478a8087121200f4102857a801f2dc457385951f16005428480330d16021c757800e806711ec249856c805f2dc43298b28804b025c5b8802d11e6009c5af8ae31dfe3ca46c98cf71afe0b4401a83bd045a2d8c3fa80790016384463282cd16d206844c38eeb002a15445b68557005e0884114822b0696378c18e83e11b9a005c585807f13f201f40128f8b0b2a00ca017c01516da155c2a8809716e200b4479802716be2b8c77f8f291b2633dc6bf82d1006a0ef41168b630fea01e40058e1118ca0b345b489871dd6373401782791bc60c5c00b83e1161601fc4fc807d004a3e2c2ca800d002100ce1888b630a420adc029843500e900be035803f160e2d7c4c3866905660c34152823b05fa03744cb86e900da27f401988b8805b00b400a8b5f130e009c5b68975134e267c5b1809716e219a45b4806b160e1174413882902f227dc50189bd00ce00bc4198781045208ac04585e9063a01443bb886503762ac418880e0805f2d8c5838b690342019c1528a58805b00545af8987004e2db42ab8975134e267c6c98cf71afe0b4401a83bd045a2d8c3fa80790016384463282cd05063abc5718eff1e52025c5b88eeb00d63de45c08e9b15e627e403e864f005e2c1c5af866905660a940168084805f378c2a88c1b062e1fe46198f07005228a400c8f8b0d5d00b60b48368804f025c5b88b6316d206845af89870cd201ac00a8b6d065e015c017801516c62da45b68057012e2dc40d08027011618ea013cb6d004e238c2158eff012e2dc44798b5f002a2d8c5b48057065e155c6c98cf71afe0b4401a83bd045a1fd403c800b1c22319416681a11dd601ac7bc8551008a378c02a8781069601dc1f08dcd002e2c2c03f89f900fa3abc61e8c331e0e00a4165802d16c614842ca806516fd00b67c58019154a29dc21f802d0c1901565b18b69034218ea017c2b7019e014c3d4863b16762a1440787810452146c17b8055005e026c119815300ee25b43f287df02be03740408ab3150101565b189e905d20bbc3488054808b2d8c5b482b3053a0242013c01516c62da45b68057012e2dc403d808b1dd600545b685571c22364c67b8d7f05a200d41de822d16c61fd403c8c65012e01142a88de318360c5c5b48b7100f6373400b8b0b00fe27e402b851b00160b341f08b5f130e19a40358f7917022e2474d81190c423e2c619802707e6185401482cb1706006203dcb6316d2068431d402780f62b4c013404596be00545b48057065e2dc40d089870cd2194c57082b3008a034420683ff054a0a74037823b01ba178404c8509013a095a04ccb5f130e01ac0368bed160e026204ec6970b120db204dcb5f130e19a4583845d02f2019a04ccaab10521ef204bc06b062502560358312804b2d7c3348eeb00d63de44e38b070c9e00645148775004a3c4c78a8f0712b630cc3108e9b152e1cfc11b409188562d8c5b482b10342172c1d3859906b209a4068804303f608fc0ba89ae811f01ac5af898700c627aa023cb6d002a0adc0298adb008e308c08d80cb01da0702046c5cb13bd022e114822b036102264c38b5e810f) (ReplayFast.packedGroup 4 0x792004c00700062d8a003cb6916c6001c008800900d6039c5af8669130e27140058063042e25c45af8987000e1c842f0806b06262dc40048b6316d2004400a85cb019e0e9c5b68023065e289c04589e9032a0182005c06b06262dc400584f1147d002e45b8b6d086a008c0234009800e2d8c5b4801116be261c334806b0062002403189c50dd61ba437386c10d6e1afc006800b0026039c22a8217011a023c1f48a3f12ea20140078753071e1cdc01c87d280270adc36a809312ea085c0e58b6d00a610d4216801c802300dc5af882d0cd201ac4e38b0715321cbc5068a9900d6271c5af8987138a037422181c71566053c5448aa70e9a0172007ca0116bd003601b8b7113ba2bec47786d7154e0eac2cd400996be19a44c389c50dce1ba401b806b11c6002401f804f0ee2016a005c06b062500265af8669130e271401b806b007e010402780590e6e16ca003c00916d2025c5b880070b962d7c4c38b630cd2005415b8b6d00a606b421a800f15c63bfc7758d9319ee35fc1688035077a08b45b187f500f2002c7088c65059a2da404b8b71000e00245b682831d5e068400a85510b8216e40068de318360c5c543849100fa1abc7c585570a12172c7948b5f130e19a458380110aa233dc6c9803516c61fd41688de318360c5c61e8b0b1b9a)) (q (ReplayFast.packedGroup 2 0x124035400596be2d943348003000a01ac00a85c916c60adc5928b6d011219e45838409009a271c00389f5103a1de408b400396ca000c5b880948007001400a8b6516c6000c5b485c916da1024003c00508d2119c5b485c9002a00843b9400596ca001c5af8009103a19a4002898711c61e7c583813f05ea) (ReplayFast.packedGroup 1 0x2d940008003000a2da2001cb5f103a000c3348b0700e20792000c00116c50016001800516ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400082008204000008040000400000000000000009000000010200080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400082008204000008040000400000000000000009000000010200080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400082008204000008040000400000000000000009000000010200080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 45, 52, 84, 87, 154, 174, 183, 206, 213, 219, 229, 235, 250] 0x400082008204000008040000400000000000000009000000010200080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j7.mp hpred)
