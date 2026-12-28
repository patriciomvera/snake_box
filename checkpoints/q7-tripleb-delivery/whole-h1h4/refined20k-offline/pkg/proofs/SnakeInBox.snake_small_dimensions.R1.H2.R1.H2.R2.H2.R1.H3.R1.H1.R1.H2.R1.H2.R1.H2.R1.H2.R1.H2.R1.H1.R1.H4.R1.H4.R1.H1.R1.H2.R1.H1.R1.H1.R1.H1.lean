import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ba3346584d)) (.fork (leaf 0xe619431843) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b62ec4d893) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1ee1dc39837) (leaf 0x11f637270))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xb4561234)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ba3646a895)) (.fork (leaf 0xda1ac3284d) (leaf 0x107607262))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x720dc1a833)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2023c4768e9)) (.fork (leaf 0x13625449883) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x123896)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1c2344678cd)) (.fork (leaf 0xee1bc33827) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x15222414809)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19623445883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc4d82302)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1be35c4f897)) (.fork (leaf 0x1de2bc5382f) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xe05b924c)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1de344678cb)) (.fork (leaf 0x1ca1d432845) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x72064)) (.fork (leaf 0x17a2744a81d) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x20220438841) (leaf 0x126e46274))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xbd5732e4)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xde1ac3382f) (leaf 0x10d613266))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xd219c32863)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e638c698b3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xdb5af24a)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ae35469853)) (.fork (leaf 0xf21a433849) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1c22844f821) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19e27c4788b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x121812)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f23646a899)) (.fork (leaf 0xf21d432855) (leaf 0x11762744c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1be35c678c7)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x17627c4e89b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1288a0)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 3 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1da3746684d)) (.fork (leaf 0xe61ac31843) (leaf 0x12b826))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x87)) (.fork (leaf 0x1422744a88d) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ba36c6689d)) (.fork (leaf 0x102a03) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd212422809) (leaf 0xb8569236)) (leaf 0x16a2944a835)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xda1942682d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xba15426845)) (.fork (leaf 0x1722a453889) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f63dc798e3)) (.fork (leaf 0x16a2644a893) (leaf 0x13de74282))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x124898)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1a233c48851)) (.fork (leaf 0xe21a433865) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xba1540e815)) (.fork (leaf 0x1c22844f89d) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ca38c62865)) (.fork (leaf 0x19a2344580d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xc214426811) (leaf 0xc8589310)) (leaf 0x1f62fc5d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1d439865) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1722dc5a8b3)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea3545a875)) (.fork (leaf 0x1722644a889) (leaf 0x148689510))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xe2dbe37a)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 2 3 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1de33c6584f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x13224444809) (leaf 0x13c848))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xc157b2f4)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ee35c63897)) (.fork (leaf 0x1e61d439853) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x15e2ac5388f) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ae27c4c897) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xdd5b3364)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b635c69893)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xea1941a825)) (.fork (leaf 0x15629c51883) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d239454869)) (.fork (leaf 0x14224446889) (leaf 0x13866927e))) (.fork (.fork (leaf 0x103153) (leaf 0x122894)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1ea1d432835) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ea3cc728e3)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1762744d81b) (leaf 0x14685c))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xe7dc8250)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 12 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(pinD h 9 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 15 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ba3446688d)) (.fork (leaf 0xd619c31823) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2023f460881)) (.fork (leaf 0x13a26c4a81d) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x104177) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb6565234)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ea3746a855)) (.fork (leaf 0xfa1b43582d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xee1cc1b833)) (.fork (leaf 0x16e2bc538a3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f63d479873)) (.fork (leaf 0x1a625c49883) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd5da4246)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a233c64851)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x13a2340e80d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x19626c45883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc6d8623e)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1422644b889) (leaf 0x144858))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x12781e)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 1 6 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be3446788f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2102202402803004)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x18622c41803) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xbf57723a)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1be35c69897)) (.fork (leaf 0x1021c437869) (leaf 0x10e615266))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023c440871)) (.fork (leaf 0x1622bc558a7) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x10f195) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xdc5b1360)) (leaf 0x2023045e8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d21a433829) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1422741081d)) (.fork (leaf 0x1c22844e821) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23a4728c9)) (.fork (leaf 0x12223c46889) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xce595242)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ba36c6585b)) (.fork (leaf 0xfa1d432835) (leaf 0x13783e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ba36c6a8d3)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1b62744d893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x10c15f) (leaf 0xe6dc6250)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 12 5 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xea1b434865) (leaf 0xf15db256))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x5d03a)) (.fork (leaf 0x17a2844e81d) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1c23746689d)) (.fork (leaf 0x1021fc3785f) (leaf 0x125643274))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xba56d236)) (leaf 0x16e2cc53897)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe21bc3584f) (leaf 0x1338b6))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d22a452889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xd95ab248)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d21a433865) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x13e25c0f817)) (.fork (leaf 0x14227c4c821) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x15e27c4888f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xca58d240)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1c23646a8c9)) (.fork (leaf 0xea1cc32835) (leaf 0x13683c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f63cc5d8b3)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1b22e44c889) (leaf 0x14968b514))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xe3dc037e)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 14 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xde1a433847) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x14620c11803)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19226444809) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xc357f23c)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1e61cc31853) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x17a2d44e895)) (.fork (leaf 0x15e2ac4782f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x144e82286))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xdf5b724c)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e635c69853)) (.fork (leaf 0xe21b435865) (leaf 0x105e04262))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xda1ac1682b)) (.fork (leaf 0x1c62cc51883) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e23bc678af)) (.fork (leaf 0x1a228448889) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xea15429815) (leaf 0xd1d9c336)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfe1dc39867) (leaf 0x1388c0))) (.fork (.fork (leaf 0x102145) (leaf 0xb255d2b8)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1b627c4d88b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe95cb252)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 13 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1a23346288d)) (.fork (leaf 0xe61ac33863) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023fc60881)) (.fork (leaf 0x1422744d895) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1ee1dc33837) (leaf 0x139842))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb5563234)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ea3646a895)) (.fork (leaf 0x1da1b435865) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xea1cc1a833)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13625c49883) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xd4da2246)) (leaf 0x3783f0600bd1682b04e03c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1a233c66891)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e6394718a3)) (.fork (leaf 0x15623c45883) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11f88e)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1358ba))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x14227c4e89b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x110197) (leaf 0x146685286))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xe0dba24c)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 10 4 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1a233c6388f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x7506a)) (.fork (leaf 0x17a2744681d) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ba3344e85d)) (.fork (leaf 0x12622c41803) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11d80a)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ee3646b897)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xde1ac33863)) (.fork (leaf 0x1762bc5588b) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1e638c59873)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xdbdb035e)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d21e434867) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xbe16c0f81b)) (.fork (leaf 0x14227448821) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e23a4728a9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe615429813) (leaf 0xcd593242)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be3746d85b)) (.fork (leaf 0xf21d42a835) (leaf 0x11862926c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1be36c678cb)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x13e2744d81b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xe65c5250)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 12 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1ca1d432863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x4f01e)) (.fork (leaf 0x1422744a81d) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb956b236)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1da1b42682d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xea1942a845)) (.fork (leaf 0x1622a452889) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x16a2744a893) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd85a9248)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1a233464851)) (.fork (leaf 0xd219c32849) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xea1541a815)) (.fork (leaf 0x1822844f899) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x19a2744680d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe214426811) (leaf 0x120890)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1f23646b859)) (.fork (leaf 0xfa1d439835) (leaf 0x11562326a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ea3cc5a8b3)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1181f5)) (.fork (leaf 0x1722844c889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xe35bf37c)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 2 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xd219c31827) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x11620c05803)) (.fork (leaf 0x14227c4d897) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19224444809) (leaf 0x12be50278))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x11e88c)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1e61dc39853) (leaf 0x110619430))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1be33c4f88f)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16e27c4b893) (leaf 0x1438d6))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12689c)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e635c698c3)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xee19c1b827)) (.fork (leaf 0x1c629c51883) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1a224446889) (leaf 0x140850))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xd159b244)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1b634c6585b)) (.fork (leaf 0xf21dc39837) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xb155b2b4)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1b627c4d893) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x129822)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 9 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1da3446684d)) (.fork (leaf 0xe619c31843) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x720d419815) (leaf 0x85)) (.fork (leaf 0x17a2744d81d) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021e43a869) (leaf 0x12263d272))) (.fork (.fork (leaf 0xa212422809) (leaf 0x11b806)) (leaf 0x1722d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1da1b43584d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1722dc1c837)) (.fork (leaf 0x15229c52889) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd65a5348)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c234467851)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xbe13c0f80f)) (.fork (leaf 0x14227c4e891) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1da394718a5)) (.fork (leaf 0x19a2444688b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xe214426849) (leaf 0xc758730c)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1c23646b899)) (.fork (leaf 0xf21d439855) (leaf 0x11462126a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x17e2dc578a7)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b22644b889) (leaf 0x147e88288))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xe25bd24e)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x19e32c6388f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2402803004003004)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1c237c6789f)) (.fork (leaf 0x18624c41803) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc05792f0)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ae34c63897)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x134838))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023f44087d)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ae2644b893) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xdcdb2362)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1b635c698c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x7a0d416825)) (.fork (leaf 0x16629451883) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23a472869)) (.fork (leaf 0x16224447889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xcf597242)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xea1942a835) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ee3cc6b8d3)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1b62744d88b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xe75c7250)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 12 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(inc h 8 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 15 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ca1d436865) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x6a054)) (.fork (leaf 0x17a2744a88d) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ba3546689d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x125e44274))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xbc5712e0)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfe1bc35867) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1d22c454889) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f63cc71873)) (.fork (leaf 0x1aa2744c895) (leaf 0x142854))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x12581a)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21a433829) (leaf 0x130830))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1c22844f891) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19e2bc4888f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xcb58f240)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23646a8c9)) (.fork (leaf 0xea1cc2a835) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1da394668c5)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x13e2744d893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xe45c1380)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 14 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xee1bc33863) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x12222408809)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1be35c6785f)) (.fork (leaf 0x11e23445883) (leaf 0x12de54278))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc3d802fe)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1e61cc29833) (leaf 0x11161b434))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ea3545a895)) (.fork (leaf 0x1de2fc578a7) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ae27c4b817) (leaf 0x145683286))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xdfdb824c)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e636c69893)) (.fork (leaf 0xe21b43582d) (leaf 0x106605262))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de33c5786f)) (.fork (leaf 0x340580a012223846010) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xd2d9e33a)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b632c4d85b)) (.fork (leaf 0xee1cc33837) (leaf 0x11e635270))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb355f2bc)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x2023f47a8bd)) (.fork (leaf 0x17627c4d81b) (leaf 0x14785e))) (.fork (.fork (leaf 0xd619431843) (leaf 0xea5cd252)) (leaf 0x19a32c6284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 16 5 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1da3346584d)) (.fork (leaf 0xe619431823) (leaf 0x12a824))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023fc70881)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1dc33837) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x101147) (leaf 0xb4d62234)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b235462895)) (.fork (leaf 0xda1ac3282d) (leaf 0x1328b4))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x7a0ec1a833)) (.fork (leaf 0x15e2a4538a3) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x2023c4688b1)) (.fork (leaf 0x16625449883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xd45a1246)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e2344678cd)) (.fork (leaf 0xde19c23827) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x19222424809)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e6394718c3)) (.fork (leaf 0x13623c45883) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x11f80e)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13583a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2bc4782f) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x145e84506))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe05b9370)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a233c6588f)) (.fork (leaf 0x1ca19422825) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x73066)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3746689d)) (.fork (leaf 0x20220430841) (leaf 0x13b846))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xbdd742e6)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b235c63897)) (.fork (leaf 0x1de1bc35867) (leaf 0x10d613424))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xda1ac32863)) (.fork (leaf 0x1762bc558a3) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1e638c69873)) (.fork (leaf 0x1aa2744a815) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xdbdb024a)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21a433829) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1422744c821) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e23a4728c9)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x121892)) (leaf 0x1f62ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b23544c859)) (.fork (leaf 0xf21d432835) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1a233c668cb)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xe5dc4250)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ba3344684d)) (.fork (leaf 0xe61ac31823) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x4e01c)) (.fork (leaf 0x17a2844e895) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ba36c6685d)) (.fork (leaf 0x104a07) (leaf 0x13a844))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb8d6a236)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfa1b42682d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xda19426845)) (.fork (leaf 0x1d22a453889) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f63dc79873)) (.fork (leaf 0x1aa2644a893) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xd7da8248)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21a433865) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x13a2540e815)) (.fork (leaf 0x14227c4e821) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x19a2744888d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x120810)) (leaf 0x1f62fc5d89b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1f23646b899)) (.fork (leaf 0xfa1d439855) (leaf 0x114e22442))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x17a2ec5a8b3)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x1b22644a889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe35bf24e)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 2 4 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xee1a433863) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x15224444809) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x11e80c)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1e61dc39863) (leaf 0x110619268))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1de2bc558a7) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x143856))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12681c)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b635c69853)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x131832))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x7e0dc17827)) (.fork (leaf 0x16629c51883) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16224446889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xea15429845) (leaf 0xd0d9a244)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1be36c4d85b)) (.fork (leaf 0xf21dc39867) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xb0d5a2b2)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1fe3ec798db)) (.fork (leaf 0x17627c4d893) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe7dc838e)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 9 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba3446684d)) (.fork (leaf 0x1c61ac33863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x720d419825) (leaf 0x5)) (.fork (leaf 0x13a26c4681d) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021e43b859) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb6d66234)) (leaf 0x1722d452835)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ba3544a855)) (.fork (leaf 0xda1ac2682d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1722d41c835)) (.fork (leaf 0x16e2bc53827) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1a626c49883) (leaf 0x141852))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd5da4346)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1c234467891)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xda1341680d)) (.fork (leaf 0x14227c4e899) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d2394718c5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13e84c))) (.fork (.fork (leaf 0xc214426849) (leaf 0xc758723e)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf21d439865) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f636c5d89b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1722644b889) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x12789e)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 1 7 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1de33c658c7)) (.fork (leaf 0x390360680ca18822024) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x610a212422843084)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c237c6b89f)) (.fork (leaf 0x14624c41803) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xbfd782ee)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1021c437851) (leaf 0x10e615428))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023e440879)) (.fork (leaf 0x1622bc5388f) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16e2644b893) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xdcdb224a)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e635469893)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x14227c1081f)) (.fork (leaf 0x14e29451883) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23a4728a9)) (.fork (leaf 0x14224447889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xced96242)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1f63746d85b)) (.fork (leaf 0xfa1d42a835) (leaf 0x1378be))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3cc6a8d3)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762744d88b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xe6dc638a)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 12 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 8 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 15 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xda1a432825) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x6604c)) (.fork (leaf 0x1ba2844e81d) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021fc2f83f) (leaf 0x125643484))) (.fork (.fork (leaf 0xba14426845) (leaf 0xbbd702de)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b235c69897)) (.fork (leaf 0xe21bc3582f) (leaf 0x10c611266))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xba16c2a853)) (.fork (leaf 0x1722c454889) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f63cc718b3)) (.fork (leaf 0x16a2744c895) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xd9dac248)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21a433849) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x4207c0e81b)) (.fork (leaf 0x1822844f891) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19e27c4888f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xb615429843) (leaf 0xcad8e240)) (leaf 0x1f62ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c23646a899)) (.fork (leaf 0x1ea1d439865) (leaf 0x1368bc))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ba354668c5)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe45c124e)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 14 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xde1a433827) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x18620c21803)) (.fork (leaf 0x1be27c4b81f) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1be35c6789f)) (.fork (leaf 0x1922a444809) (leaf 0x12d653278))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc357f2fc)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1e61cc31833) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ba3544e895)) (.fork (leaf 0x17e2bc5388f) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x144e82502))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xdf5b736c)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e636c698c3)) (.fork (leaf 0xe21b43584d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x7e0ec1782b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1a22c448889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xd259d338)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1f636c6585b)) (.fork (leaf 0xfe1dc39837) (leaf 0x11de34270))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb2d5e2ba)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x110a1f)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe9dcc252)) (leaf 0x1ba334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 16 4 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1da374688cd)) (.fork (leaf 0xd619c31843) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x2023f470881)) (.fork (leaf 0x1422744d81d) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0x1398c2))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb5d64234)) (leaf 0x16a2cc4a835)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b23544a855)) (.fork (leaf 0xfa1b43584d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee3d479873)) (.fork (leaf 0x16625c49883) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd55a3246)) (leaf 0x1171bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a233c66851)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xba1340e80d)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1da3a4728e3)) (.fork (leaf 0x15626c45883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc658523e)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1b235c6a899)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x10413f) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13225c4a889) (leaf 0x146685508))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe0dba372)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 1 5 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 10 5 (by decide))⟩,(bitC h 29 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 13 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1a233c6384f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x79072)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x14622c41803) (leaf 0x128649276))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x11d88a)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be35c698c7)) (.fork (leaf 0xde1ac2782f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xee1cc33863)) (.fork (leaf 0x1762bc5582b) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xdc5b124a)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b635469893)) (.fork (leaf 0x1d21a433849) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1822844e821) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e23a472869)) (.fork (leaf 0x19e2bc4780f) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xcdd94242)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f63746d8d3)) (.fork (leaf 0xfa1d432855) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1b235c6a8d3)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1762744d893) (leaf 0x14c691520))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xe65c5388)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 12 5 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ca19431825) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x5b036)) (.fork (leaf 0x1422744681d) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c23746a89d)) (.fork (leaf 0x1021fc3b83f) (leaf 0x124e42274))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb9d6c236)) (leaf 0x1722dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe21bc35867) (leaf 0x133836))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xde19c27847)) (.fork (leaf 0x1722a452889) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1aa2744a893) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xd8daa248)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a233448851)) (.fork (leaf 0xd219c32829) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1c22844f899) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea394628a5)) (.fork (leaf 0x15e2444788b) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xc9d8c240)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1b235c4c859)) (.fork (leaf 0xea1cc32855) (leaf 0x115623444))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x17e2ec5b8b3)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1b22844c889) (leaf 0x14968b288))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xe3dc024e)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xee1bc34867) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x12620c09803)) (.fork (leaf 0x1be2844f897) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be36c6789f)) (.fork (leaf 0x15226444809) (leaf 0x12c651278))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xc2d7e23c)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1e61dc39833) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1de33c5788f)) (.fork (leaf 0x1de2fc578ab) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x144681286))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xdedb624c)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e635c69893)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x105603262))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1c62ac51883) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1da3946686d)) (.fork (leaf 0x16228448889) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xd1d9c244)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1f636c6985b)) (.fork (leaf 0xf21dc33837) (leaf 0x138840))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xb1d5c2b6)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x17627c4d88b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1298a2)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 13 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 9 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ba3346284d)) (.fork (leaf 0xe619c31823) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x7)) (.fork (leaf 0x1ba2744d81d) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb7d68236)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1b43282d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x20230440841)) (.fork (leaf 0x1622a453889) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x13a2644a893) (leaf 0x13d673282))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x124818)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1e234467851)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x7a0d40e815)) (.fork (leaf 0x1822844f89d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ea39471865)) (.fork (leaf 0x19a2744688b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xc7d8830e)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1c23646b859)) (.fork (leaf 0xf21d439835) (leaf 0x114621440))) (.fork (.fork (leaf 0xa611421803) (leaf 0x17e2ec578ab)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1422644a889) (leaf 0x148689288))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe2dbe24e)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 2 2 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1be33c6588f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x640a813024043084)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x18628c41803) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xc0d7a2f2)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1348b8))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1de2c45782f) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e27c4c897) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xdd5b324a)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xda19416825)) (.fork (leaf 0x1c629451883) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1d239464869)) (.fork (leaf 0x1a224447889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x101153) (leaf 0x122814)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1be36c6985b)) (.fork (leaf 0x1ea1d432855) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f63cc6d8d3)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xe75c738c)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 12 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(pinD h 9 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 15 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xda19422825) (leaf 0x12c828))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x6b056)) (.fork (leaf 0x13a2544681d) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba3546685d)) (.fork (leaf 0x2022043c841) (leaf 0x126645274))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xbcd722e2)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1be3646b897)) (.fork (leaf 0xde1ac3384f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x20238440861)) (.fork (leaf 0x1d22e454889) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f63cc69873)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x12589a)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ae35469893)) (.fork (leaf 0x1d21c434867) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xba16c0e81b)) (.fork (leaf 0x14227c48821) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x15e27c4788b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xb615429813) (leaf 0xcbd9031e)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b235464859)) (.fork (leaf 0x1ea1d439835) (leaf 0x11762726c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ea3946a8c5)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13e2744d88b) (leaf 0x1458da))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x128820)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 3 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1a233c668c9)) (.fork (leaf 0xee1bc33847) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1322240c809)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1be35c4f85f)) (.fork (leaf 0x13623445883) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc4581300)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x15e29c4782f) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x145683504))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xdfdb836e)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ba35469855)) (.fork (leaf 0xfa1b435865) (leaf 0x106e06262))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x2023c4778e9)) (.fork (leaf 0x12e25449883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x123816)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1ee1dc39867) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x11a804)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1478de))) (.fork (.fork (leaf 0xd619431823) (leaf 0xeadce252)) (leaf 0x1da374668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 16 6 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x8ee22a8457016508e62098411015d08de50e889315be225204aca150c82025431e413d827a0c9211ac88f143908ce4ad8a20808b08fc122804504630944059422f890a2892110c46d1449087e33386691465010e02180b282eb21f40ba41b59d123a2c0da89c31439087646b88d10169086e2768386843322dc50f421798c631e2108ccad04aa32ba107c937120108365128405093e080a105c897143908262508202840f09e450c41fd90a607f2101c46b1449033e73980cf1ce907f6328894083ef02d43e1889683b326ac56c89b081c70eac54d83a68127024c0718a1483af36646d741d59c12030c70541cb9d2a072a0e8c7c91441073e54e84c4839b0fec26041ad835a3a7a0e5c1ad1d39071e49f8a1e838b0f6451841c3898e2a1425f41c185e61f3451041bd8bba16320ddc4dd098506de72184591c8906d674484ef1d1506c64be846a835f286c40b8ae3102906b674c80d11d3506860d08a14835728542b2819c834f1c1438180b083471dbc56c8774834318f4562863e833b28543cb85e10c79060e50f892f117506064208843146505fe4eb89db146505f62158a95085902b605680b482f720d4571883282f31f244dd895a814b029450e417784ee28620bac87b0161024e0498a1682e703441cc850e82e302d40b787d31075012e5108427085e012c22a80b282df211441f80b482d318b45094165880a058e27e84be82ab230c0aa416186ce0da405740a5814a224c0aac8c70169053e3188a12829b1b245118405094611d20a5ca1709fa024411f414793a227042624145942e092453a82448287024450b40a5943a223c0528892828303cc09fc35f06b602ba09ec33b068202ca09dcebb1d9503b60768d10827303b4687413781da343209ac0ed1a1504960768d0881af035c615412381ae30a2090c0d7184d047e06b8c24823b035c61140db81b6307208dc0db1835046606d8c18822f036c60b411581b6305206fc0df1801044e06f8bfe8223037c5fe410d81be2fea085c0df17f104260788b98820f03c45cb410581e22e52081c0f11725040603c8b7681cf039c5b340fd81ce2d92075c0eb16b103d60758b5681bb2d2407a80dd167503ee07a8b3681f30bc43e78a2081ef217450f40f387760ea2077c65b0cba28ca076cd050002341a011ca1b0646008c19540e596de2dc4044c5a301122872071c5bd143d037e5fa80bb17ed036e6088c1301b3285c0b78a2281af307c05f8c20819317c40648a1880fb2f240768bca8017002c5ed8bc91796035400580e101e22f6c03e8b8917322eac0058bdd17822eca06acb9d14ce2e7a03ecbcb17922dfc52c8b80801703dc03e80f1173603845c680ef16fa039c5b680d901ae036c06f80e301aa002c7648ec715f9002e0058b0a81ab035458c40e381c62c8a06fc0df1661036e06d8b4081af035c5a840d981ca2d7a03ec0f101c201e407380eb175e2ec45ce8b9f17322e245c58b7f17022de45b38b5901e6037406c8b3916762cd4594807d164d03ce5a48b43168a03f407940f7978a2eca07ac0f5164a02dc59340f581b22ca2079c639142903c65c780bd1721038603c80ef16f501e607880f301c2037406c8b4b169a2d1459c8b3b166a2ca403c8b2681e703ac5ad40f181ce2da2077c0ef01d603945ae40ef81ce2daa075cb5300062d52073cb6101722d8a072c0d701c22d3a06bc0db01ae2cfa06dc0df01b62cba06fc0e301be2c82071c0e301ca3b1c7628afa81cb002c58440e381aa2c5a070c0d701ba2cf206bc0db01ae2cb206dc0df01b62c7a06fc0df01c23b147618af881c3002c58340df81aa2c5206ec0d701b22caa06bc0db01ae2c7206dc0db01ba3b0c7608af681bb002c58240db81aa2c4a06cc0d71636036406d8ebf1d7a2bca06dc00b1601036606a8b0e81af035c06c8ec11d7e2bd206cc00b1605035e58880d5941e2c32005ca0b15fd00260048aaf0015034e0048aad001503460048aab0015033e0048aa90015030e0048a9f0015001e0048a8f001500160028a43000d02fe0028a41000d02f60028a3f000d000e0028a3d000d00060008a3b000502ee0008a39000502e60008a37000502de0008a35000502d65088a0d145d02ce5078a0b145902c65068a11145502be5058a0f145102b63f4800681571f9400340a78fc6001a052c7e1000d028e34d800681431a64003409f8d2a001a04ec691000d026e347800681331a3400340978ba6001a04ac5c9000d022e2bd8006810f15dc00340858aea001a041c571000d01fe2b5800680fb14fc00140798a7a000a03bc0070a760012039c0070a720012038c0070a6e0012036c0070a6a0012035c0070a660012034c0070a620012033c0030a5e0002031c0030a5a0002030c0030a56000202fc0030a4e000202ec0090a46002a02dc4ab001101661f6800880af0c44002405586160012029c3070009014616a8000809f0b4c000404d83020012025c17b000901160ba8004808705cc0024041814e001201ec0a3000900de0508004806b027c0024031813a0012017c099000900ae04a8004805301b4000402380ba0012010c05b0009007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080150005004600080130005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x49416382711a2e0a64693427184e234d2163cd3f1a8103b667380ec821b3394086410399c6040a150ccdf01f904961e38125054233741638cec85430a8467d43c7998e0f0e65883bf99360ee664283b598ee0cae6308195989a04760858c3c822b2f9407a410b8536065408e8115180e2f8c0854195832a30c214dcbcd04df2e845db40e5966a039209dcb3301c9042609d810905363ac2084c1091d7104ee09d826f05363aba137c1091d6d033e0678e7104de399a067c0cf1cf50a8e1518e6f04de3992151c0cf1cf10a4e1498e6d04de398a149c0cf1ced04e609c81c71c0d04e60ea8e12826f04dc0e38e04826f07547084135826a071c700413583aa3832090c121026a0a64697413584e234f2090cd3f1a91047e08f8121053234b2090c2711a75047e69f8d468233046408f82991a55047e1388d38823334fc6a24117822e046414c8d28823309c469b41179a7e350a076c0ed022e0b1c67a41178542340a086c139021a0b1c679410d85423402081c13702060b1c6784103854233fa07ec13501fa0b1c67740fd854233f207dc0fb02420354605811881f7065461a40f581ea047c08b810d181103d60ca8c3281cb040c14980e501fa03d407d82a285b3102c51142b99cd20adc735428b928a19fc379833280a724f450f40018002286c195802300a60b62022c045142d092605c80910491097e50c87970571096e05c828a82af093c0ab825f04b505960b28a2687672f845ef865314250eb62628a2682fb05f451041a383462862054c0bd01510e8e25f8a268743131c513439f888a288a1cec0070f5d0e1e1c38a1c873300043dc439792ba2882068c0d113d5001600287ea81a7034c28a43938c52284a1c7c62b14250e3644a8a1c871722f450f4389912228721c1c00105b10e064498a1c86ff030c4a0437d903e286a1bcc81d143505262138a20817702ec0a44377871a28721b8c0c307e501be05c806e86470c8c50d436f816e00921b6c42f14410dae2128a2086cb10ac5104363885228821abc42d14410d262278a22868f113451143458896288a032c00300c90d0e2398a24867311b4512433788e2289219ac46f14490cce05d867a8487090c50b4245848a285a120c241142d091e1238a1686630cac50d43298652286a192c32514350c9e23a8a248643257c510431f902a286a18cc96114410c5e40b8a1a862b034c4ff43139172287a188c9ab144d0c3e4d78a26861b269c513430b8ee62862184c9b1144d0c1e4d68a26860b26a451343038982289a13ec27d143109fe13f8a188603190c50a42f98172163217bc64714290bd63228a1485a71dd450c41118c822852082c76f143103ae3b58a188013002428e40d58222284c06a8be917662f7c5f08beb0ca628545e58bcf177203ac5ce80c9173d0356169810517962f245d98bb901aa03aa179c1e705660a0210ecdc9043a372a178ca190eda2b3c3b842df818a0304057417982f2288216ec3ff015d0b5e2398a2485470a8c5a34105820a2f4a0dac1b51d1d0b560da8e8c85a704145ea40e581ca2dca149c29317050b4640c8a1a859f35d41a18d76859b289424182b707ea11ca165cdc91192372a164c6df03c602d400280b2858f33ac06f8ce8858b32f46508c98858335d44238d76857b0c9c50d42bb8f2e1daa15cc5fb0ed50ade2518a22855705b422642a782c21322152c4a108d5070e51082ed09da109a0b1c8c5118228ca083c85d10c204060b18a2681e3285c126824681d30ed41ec83b081c328640c8828904fd037e3cd8a19056e285a06dc1c3144d035e0c8820680fb0e544648a1c80f302dc2a5400b854a0a9c06b80db01ce303c06f81070202002c03c80e101e22fc45ef8bf3173a2ecc03e8b9f17c22dc43028a1280fb2ddc5c5807d173e2e745f08bdf16fe2e040748635142901f65cc8b87172e2eb45e0807d17ad04060808ba717662ef2083cbb3020e2f045ec800b17e50a9e0ca8c38854b30ec6244113832a30da073c113054a04145ec80e7020e2f0a152cbef020a2f4c5e48bcb17da2f845358bde820b039c5de8bb281d703745d140e781ba04045d440dd820a0a9415380e701d60a8c06e42a781ca2dd2152c29317090a8e5a1856716890a8667b800719f109c669880051a65071e0e38a151bfa0f946ff41c79bfa071c6ff426f84e209bc5108e6112ee397a138ca1b1cbe1254730426f9cbe08bc73041b5836a3a2c1378e88836b28840da8e8b04e23a220dac1b5144d0a6e75580d31d59042675980091d69041e0808bad02120a4c0708b888203041c14d80e502010a6e1498b8681cb03945094195985a30bc0ca8a248533287c69187d71a4908fe11f8a16852f28841fa804a85272dfc0498b8085232f7c5f086650cc602d2147c0b5017a02ca146c3fd05ca10c2145c86b0b2e1632143c357108e286a142ce4308be3912045c6c90136022c05a4283911a287213dc1e51461026e362809b0d9109e61ac834f016509de51389a715d626ba139ca25093e11d2138c4db013f09bc51040998132027c363426f937e137c513426d942a190404a826b8c9a02d2134c1e903d602ba029c0530165099e23d84871461099651882af049a0912131ca250916063423642618c5e284a12fca550455096e12781570459092e2728253045109260f5806e847b288424183fd084d) (ReplayFast.packedGroup 6 0x114c01c80fd1ad504662298118823f114c08f43f188a60fc2073c13b01cd035609d80d4822f04ec2298039022d0efe01c813b08a60efa0fec13b007207f2132c13b00720992092c0390276114c0928d90809300e409d8048851f04ec01c828e84df00e409d826f1991047609d80390239042e09d80390215045609d80390229037609d803901b90fa600583e887af03941eb40cf81ca033a1f0c0e507c10a8e07282a285270394149441982be106220bc15f082d04de27181368273138c6f7813887c7057c70d42c382be38720e0c5e70bd602c207cc0f903822872004c503093a0f8c16180088a1b05ac05d4021837200840df42bb85762862285c16d048d14261fa8a228a0f084465d4501942a01b42ac826c89ff1d2c3a480b489f70e2456d838089f321a443580b0837b35d40de8d7689eb2f843298bde89e72e745cf85e5142513c67268e351c7113be72184d31c8913a62458191067f0ce45528334867b0cf419f8a3089cf1fe41c2c92f1201022607c8385011208d2257c4af143d1256512848b03120cda23fca19020a0c2c2fb81a687cf06b41ec81cb09bd0ae63f687f1016103ee2348a22801704ec1f3800b03a6312a005c0fb0015057e5128e1505b2385a09dcc0302be3012072c2b9144900e601c80e51426155409d4039943604ec01c80e488a7114c50e847f092a286a271cdf31be213861e88a1289bf3aa408444db8322127c23b403f807e009c1b744d392e225bc05a44d194421a043df823288c7284c326855308c60e3e55c838e899b193c3288a3288c7118c50944cb943a03e42d08234898f2aec10544c5942a02d42ad826c845f25dc1178a2089870b9417fc2ff07050f46261892507a2286a261c92114391306016836e813b027436344bf8cae195451944bd944a064425dc483067112e627e84c8896f392c72681b71c6638e225ace391c8d03765d980dc8963390c4b88e4483a731740e98c5e895f231c2d88312895b044c09144ab98ba1b7c62f44a989b213221ccc15d06ad025e1058097046907ce3de839883e307c40f980ae894b20dc57088388947367c6d3449998ba1b5c62f44959a26070468a448f8a0a288a229cd1301f23452228c45308a10cce19980b0890f37046eb448587be285223fcd1305de345223cc49f064d11ce7158e3b1c9501f603e80b288e30f5c14981ad07b2044c0e5812288a31144518446f85662852216c42d1449066651284a1033111b62cf88988717287c0aa80b50fa60e2a13ec23301420c620bbca1902ee29dc13e446b85ee2b040884085862e02141be41f7943a02940aa859f03ed118e2a9864d04c1118651281910443289424182208603285432585b10601117e26e830288bb28743e489cf04690be62db82f8833328940cc8202813f13c404f445b909e213451942ef81f20bbc50e444f848629cc122420983120822226c2b7093e20ca225c6a7032203aa03cc54f00f1112635286a30161111e3538338888b063405742b185620a02220ca1d0f920f4a21eca2106320c843e286810169029e19080a7046510ee240842c885f0b641fa8405144226f4182442d867229f419342dd87fa0b721b5ca2102ba124417681c315420daa215c2e10705109e50d802d084d10a61728382884f286c1768491064510964a189450161108e4a183d58faa0e6207cc0f90f96286a1e9ca1d120e08d21e7c481144a0fd413943cd9c4a38da09ace191bea04d21e5cdcf1bc10f266d18dbe878f368c6dc43c39af636421dfc0fd1ac90ee66a88d64854335446b5429985420a621daccb319910d666598cce83fb07f464e432b990e3272164cc871945047608e8c78858f30fc62a40498092313a14dcc3f189d09c613883d51bc509c613883d31ba109c613883cf1b7509c613883cd1b4909c609283cb1b25049608b83c91af9045e07e82c71acd03f613880fd022e049468d427184e2354a07ec28f01fa0f1c670428f84de0f0c665426f84ca0efc65a426583fa0ee464f41fd83fa0ed464441fd823a0cac63d4195950a135450b84cf04c90476085819518c9042e024811d18a1012608a810b1881009605b80490049030e48c80c303f906f61ac884910a20d3c14741b58dae076c16440f590ee165405c86f50b6e06f206ec0dd179e03d414d8be6822b037408a826f17a1033e06781b487c3033c1f043d787ae0f82210ce411ca1107e71f8e50883b3904727441b9c7e393a20cce1f1c61105e70f8e2e882b37b409c440f9b8a3772206cdc71bb5102e6e28dda880736646d844019ae2361a1ffcd731b0d0fce6b98d8887e304846ae40ed99aa03b21f7ccd701d90fb66548cbe87d732ac66043e99902324a005c00b18e10f9e0058c6e81bb0f9c06e8ba487cf2e845dd41099d460422091cea10211046e7518ea682273a8475340d581aa316207dc0d518ad002e06a800b18b5039e07d8c4281ab0f9c0898123023603540738c0c87cf03ec62343e581f63112084cea5021106b674b81ac836b3a1c0da43e19d0a06d216ace8305a90f6674082d4819f397406743d79cb6033a151ce5905450a4e72b82a283ab395414941399bf604e209bcdf9026d071e6fb81d5038e380a0eac1d51c1d0f566e683d39b6e0f3e6d083cd9b1e0f2e6bc83c99ac60b1e1388d4e82433484090411f9a3e047a08ccd1d02310a6668c811684e3))) (q (q (ReplayFast.packedGroup 6 0x32520d6c5810359072e2c081ca8b270d846ca4591885a31fa2c7c42d18f916361b08d9688bb247422e403b80760dba0a9c3a914ca0ec2012c0af05be00b401240bb82a602ea2c5c02d0ac113160ae84d902910e9e16f83a6824b28542f0893b0602131208bc42d06c2032408b83c30b0604921f3c58107c20f9a2c4c211192d161e0df80bd09a50d661ac81028b0b285449b8110809b0134059420b8f92082a2abc15d0aad160e28d8d608b03288c74885051d250d866c583611b16287c4308d8c86c328741b08d8c8a0f329c162414f82d22ac40a744858a72178424280e284bb097450b442d98e607bc63a436d944a122c2164365942e3264652850683df07bc50b434186da29c41b2403380660d040f0413d806604f22bfc5191c7515f63fb87f9016111160c98444845b055c116457b87720ace1da8298845b08c40598081045909666568259195d05de50c82b3018e05da2bcc3fb09b20e622bbc85d143d13ce11783348217032450a8bc909ea042a08ac0c9022a284a064cb9d173e13cc0648a148aeb323465085128ae70f8c6b64283943a24742d08282873328842418398822b045406e84f51795082e50e8907041515c624583348adf064c0c68160875b289c20283ac86e328641448a1903ea035a096c12d06a20dc220cc3b7083101e62b180788097288405982eb009501e62f680788adb28643be82f084f335d413c8d76873f15044888901018e0e7a2b5c103196e3332192cd75064a35da1c3c4f11c4d0dde0f3827e806f0e1c01b83768ad328742d085688207071c0814039838e00e214cc1c7053104360e3810c87df071c1f740ed838e03b208bc1c7022d0efe0e383be824b071c0924569943a270411a44738bc611ca2b0c0c5008e0dba2afca190d46097a19bca2507ea120c19b42b185120ac22adca2713822174188422582ba0a240f8807b04490d5e510815b08ae0d5a2abc4ed044906fe0df80fb01650b6616c8a248aa328942458191067115362b287970135152e6ba88511aed144e1088cb6895f28942458446891b03ec289432189aa034a117c48d045e286a106ca25064229e4106438b895e0e2a052c0a51439144e0df85128a2f0a7c06f827e814b145c0524453943a230c229454984a609345184167942e093c0b382428a1b1bcc37a80b088df11bc0bb41c799b60a7c66c40d5838e035427d8c5281ab035463544fb98ba317c53f8c4a88f317ac03c42f38512031c0c882f2872f07a4204850c85f70bec1c14321880a11e201eca21072e2b74190403180a624bc1d8402b816608c40408031007a00ac0544381870213ec1e2c3c514350ac60f382b08a8f1f5c50f44538f8e131a20cc3c11461105e1dd83b087d7101c204852c845708ac52a822c81a3271c06842c387d6329464c4271920e2194480415f813e26ec1d6413b82be04ea09cc1390275046609c84168207040c08c41c781aa31b209dc2c3083104d61618e2c8243071c6e78de6807304d42298039027609c208fc11f08a604846af4545823e356a1f1c11f1ab1071e0e383e2826f37ac09b452d819614b22a1c0c90bca2852282c505142d150606485ff142914e606485fd1429130e1ad84c28a23247429c41e389fa078a20aca190f2e1052280c06b0a011426512897d0a120c9a274c4e9144908261048a24884721d4211443b8876289223ac2b708e90aae51184fd0555140e4388510864b212413c88510a050a167218e45050a0c9227dc4fb14390f3e1e78a24858f0f94163453f880e1024057453d8dde0c1229dc383015d14e62d0853486f3154c1bc453784720e0a29ac7c9139e2262299c481067114c64fc890085ff101c17f452f9bd204da296c0cd015d14ae48b837e8a53037c0bb4527819601ba064c0c9142514960af841686a735346aa428786a60a1c51845238216047410b81d318950e6e1cd8a1f05962872015c02b005e08a2290cdd309e30f8c6f281c6889f007400a8a170462023c227404192ce391201ec037008208a2018c031007a08a21cdcdc90736372a094cbe117be04a450984f51429137e7108e271c7a10841eb81ad09be072c1ec84f10525147e0db8a22850f35d41438d7686a735dc6ba83530a3b0b0450d451b9aea2a646bb43cb879604d227fc9370aca20da239c93712162402185ca1901d62b1c185418f8cc6284a0c5c18b031e02ba01ac225006a08aa232c293058611ca1cfc937142908c61278230868f0d7426e84c880ab0e7c02a8346875b289c27e81ed07590a5e51084ed05d60a5a192c46514610af665684ff195d078650d82bd15220c920eec1dd03c228c228cc2c31c55145e2ce80b485df288c250839e837f119c51140f985de03e450d4043837e008402145158efa16841c9451389a6000c059413d827a286a121ca17048e295c121415982b2115c21840ab9ac235fc6c082c11a9a0ee2042c37d010a02ac05a45118bea0be20f1ca27091e287c437830683b7317462f81db03c602ca135c64b04d5135e50d82e7066104462b28110839b289c26b81cc8a1f136425c4503817e02d2271c919124628ca265ca1d1382132a252c97910861292263ca1d098e0e22238ca190bde27e417840e581ca38f421084f108e110562f082d282bf138c20a413582be138c09a41d581ca07520e3c4e3038d0f9609d83e48533114c14c40fd8276) (ReplayFast.packedGroup 6 0x28404240db8b3a0e3204fcbe1043e2f7a04cc59d118e226202ec18d02a1016e50980590fde289450c819100b2241c3e4837104fe07d402d8123019603341d280df0472027c19c84bd045e0c5c1be8a23142a15040fa82b7073e16142b2883f0c2209ac1e9809903762674119405b943206441b88a6304fd016650f8a2500b22a94511405980b6289450985bf1446286c1b6848b067215bc0c9844704c60c8415b8497093a16ac4dd8a1709fa07b406d84b9068e133c229805900ba165202dca2500b62a9451140db849a0fba02dca2300b6284c2df85ef1216289450d826309160ce40c9816101b6289450d848b0672016c2df8a1304c6064c05781fb0ade242c2f7830313f224044978a1e8607059450b40db870610fc50f80db125e14c204fc09f13760c0a2dfca25143628641b881238196033411c85508227044c09145b594321bbc3be8470869f353450d85af05aa35d46bb834f0771016e02d8a228b4f165c11a405b8b4e289450d848b154a0ce42da8a250fee1fe450d848b154a169c22384e90b7e27e40d3825f142a016c50945bf94362894552848b04c60ce40c98a1703da058408045b58ade16ac50f89bb1436122c55283390ade0c841318a1303261284223849d092e0adc50b84fd03da12e41a384cf08a6016402e824d0b2b165450a854d0249165650b81ed09fa06542ca82428b57036c27e8a1680b7285c0f684fd1436122c55283390326098c22384e9093a125c18583210ade0a9c06f84cf00b610641db80f1032a165622185948b4f289450d8a1906e2154420884130a5901fe03f80b48b4b1b4c36a8a328a2b284c48e854f0a2906ee04e8aa7037516463be84148b1b037414d45899ada152e6c185788a7736cc1e3448d86ba07561dd815283770d740dd40cf9c5238e47268293019e044c0ea812287df286c12983290b550f9e2d782d50a960ee415e82b2879b38a471c8e4d0526033c08d810903ab169c0ea8e471c9206dc71083cc86a3352c123434b9906322c16485b484cb370c6eb41df98ba077c62f424785420b042d741cb9c8e072a102cc8304ca0acc2c48246829708140a543298a920d441a5416b813e131a022c01d011e01120a5ca17057e052a02dca1714360ca4191802300b600b41a58243028a110c0b581430a750f0e0388069014906d60da8c5c872f390c2468e44856331741cb8c5e844b04d41e18e3b036e392c21083e681cb39fc07282b11c4d004e009800d0449047e1f7811e81db03b408f43f187de0fc20d6c0ed07e1046e0d6811a822706b408944038b1a100a2c7c58d1b5915e62c68daa81ab03542c8410d99a604322bacc690b1d0536117814c873f1fbc1cf45238a462872249c5a514390f5642d83d4806700cc50d44858bde121203cc7f500f107462458a1b045e120c0e881ae852f007400c82968643124c190445d88ba28720a7c14f1425130e2bc8a2087f30fe426143b58aea285a14cc3b50531164e48383848b171364181424980f60922158c59309e109be0c282b0848f09bc14c4187830e162a017c23f005e091a1acccb706b115d664c857486970d2c11845bd8462089a2c9cdd3014736cc6de406d942a01b405145158a2a284a1bbca1905120dda13fca19051207d413f4087942a09ac043826c87b30554288438d918e0e321dac1fd04220ed2100c20114310cc614981d507b10806100817685ab36042c9412f97c204bc5ef41cb819e07540d682d50236072c084413197be04c4198451b899a053a103c51b0531062e0c582068a27144c50b45bb826a38ea1a7c849069e0a6405e851b8b520ed2216c49903790e4e6ba8d770a9610b2041c083072502ae2c9851b015516e66b485ae8b6b285c1088cb6855b285c15680f08b67334408641bf9c8606fc722432187820c8226bcc670b1d0cee19d84d6836b06d462f45af9afe164a1a5c34b0a9107e60fc81fb015d09066d38dbc84532a041204227844e29b411445ad842e32322d5c419065116a610b832a8b4f0b540e5457b8af6071a291c9bb0a4502f662e8c5f03b602f41cb4103999a040a1f3c29307cd0cc60998a3086530ca450d4321853a0c82194c33114960ca2147c28f053116963e489bb012d161e72185871c89168e2cf83c6898b1314510459f8772071a29eca27138214f222dc3ab01c60e0212eccad04ba32ba1c5cd7508b635da1a0c341144105a650f893b0715020e04181688b330f6c1db83aa8b2b024429d43d187a2242c1d445818aba117a2aac3d112160eaa1eac7c107a911762d0845c86df13041b78a1b0aaa24743e4831687b3033c16a83d88ab330ec06445238f9208d222fc45301490e5e36b86df016905460a8839685ef123c27e8308824b28543cb8124814709ac2808559010f2b0417b407f80fe021c364409d944e0d7422f403b81460272013c0270075137e1df81c6895b36a46de442d909202d21ecc1ad039612b21b0c3d90395016650d805908320cc202cc05b083228c402c83b0819310b4064852280730d84064842d00710f0e2c084de81cb160407241c786c20f0a07ec42d0192071c07e440386c2100a0ebc36103ad0efe064842d077d07f6064842d03f90996064842d04c901260648048851f0324216828e84df0324216826e823b0324216811c81bb032406e4217885a085a1f4c42d07d1002e216800b1902)) (q (ReplayFast.packedGroup 6 0x844147415182a228920abc26b02ad054625382c4818f104450d8a13144605442138275018e289450a8043024a24ec2b287d3036205ea208c4270aa1055e3be8410827b286c0ab848b027a0cec0594043944a127c1014035806a010a0a8ca131446109c13a84e91436031c5128a15127615943cb81ab0b6e066410181b10136127c0a8442f8596128a0e7ca2709fa073a213ca2307d62892171ca2713f221bc171442188d628521aac3551b95104e06584bd019a0b7451244118b36053a17cc87705f10f562998a2480ff153403f42b981620ae413f42d195ba0b42171c42f144509762d783d51aed096612e8258847b2884171823c857b28542fd893701290a2e51281910515086651284810431096615e8a170006096405940cf819e287a204c21d000601f21f3c3e7144d0fbe513885d06650f9e21289bd061d0d0e2418342817702bc16e80ba87bb289c432833283e70ae40f9423f803606f2114c229047d0f562d783e7109235d21e9c4f10a76375218ac91d139625d43c18314879b2894204820284e324dc13841e389fa078a0adca2106ae2a4c0ad43cb8a0a288a1c0c38101f20c8a028c0d51876039a000c0510001078e0f18a26814b287448e80a4876307b42874363880a0ec21a6c19706c5047608e834c83f307e45134399873228921b6c36d1435056e0ad8a2084ff1a9413f43c58b222862162c2c5144906ee0dd8a2681b7036c50e43c3879a288a1d1c0730785073e51381cf07450c3e513830f15da0c120ecc1d9144d01f603e8dc8859b286c1dd84268033006400a81da8037007c00d81da85170b34511407980f202c4341828a838728840ae849103850efe512820314f20c9a1a8c35114350ed627e8a22869302fc10e41e3891e078c578830c8187232c49580c280b71a0c33e805a85cb288427682e482132864377810885cb2884172823c868b288c1a48a750689088e1288222876313f4181407d9b960e6c03e43a787ba0ec217aca1504d602d42d882f482fb28841fa845102f9088e0408222855b285c0f682ac80030b94000437d93760df21d2c537015d089673e8224873f079c1448156873b2894117833880a7014c50f438783221a9c50c4355919e235451942fb8596367a16dc2db05f50d361c3810286533754278424384a2090a010c29f00f61114010424f849e0944194834d06aa02ca09eca1b0916005400b813c84bf2864224825e8733128424a423d9442057411e42718fde09c21c6c91f07890e1e08a83e518a6135c1da437d944e27e443283048133247404c4335944a062424d847d06690de615c83d486e30824511436f944a101c104436d908a0de21b1c561015d0d2e51083f504760e621a1ca2507ea12841a141799a9605e20dcc29f02ba06e2113c1ef0dde089a112ce35044a288a1a3c48b09b5014e02983df0601056e0ad845706c50cce51389bb084a0c120a1c143047d0c66497857d120107de4e081f683f307e42c543179ba60e1c0cd43138afa11ca0cdca231c6a06dc25a41978336065a020c0411c8508ce1178232858b06242b842b7942e13f4285428387be0e9a0cbc197015d08661fd8326821b32dc086421787c61622107ca130bd61452102c2b714490806573828283ab360c20141c7858235320bccd610582167a08dca1b123a153c0d740a5823602920afc13f03a9048e0aa86dd02c5046e3e184c6821307042b640ad817a07f2050c42504660c6405080ac81cb046c08440cf86262b8410c406d93f2083a01dc03b14420fec24184c48077289401d84a1144500ee512803b154a288a02cc413082201b201dca23176628945098db3143e285c01d805909fa0c0c24f82c10f9224740af80991ac230ec07380d50016312c6298115053615d464882c31ca60b2c6ef82b71b3a114c22e84c7046a0ac46418597042e0174645834b194e0b14086811f0802075c2058201142a0bcc66181030a8a35b46c185791b82375c2978139019e15bc0b08339016e08bc245848303a2352c71085531aaa14640aa8d690b5e369c0728425024605e433e82b8819f0b2c6ce849f0582358461d80e701aa312c6298115053615d4648845d1906322c65382c50f9224740af809908a60ac410b834b021a0adc26382350b2e080450a82f31986040c2a28d6d1b0615e46e08dd700160b0c08f840103ae102c6ef852f02722f2c0f684fd093a125c25c84a9099e13547108519026208146ab8d690b5e369c6de8dd309e2389c0678c3b056e127c0af84530f92131c22e891d046a165c1008bcb142a0bcc6618c4b01320ac424b849d03da12e426784d5026208446418d61077e3262067ce3d038e10841e383cb1c6a033a181c1ed068d04c60988be0840307b449d856502f61f54451830304021e5c2f084490c9215341354303833a068406f80e082a305440bd427f8ac611e211cc445067101b650c852d06e101ae035806c841f17ec10741379ba604da01dca2500761284511421f8a8a35b2105cdd5026d05463ea8448812f231c236405b88920cca01dca1300b6289402c8a170076288a042c2f3179100ee0f689070f920adc55284fd00ba057c1a3820b0882025c50f87ef0bde241c3e48593118a27e44fb89f1074605842b783a5067208bc24581d106fa0dbc04286110c3a06042b386d30f1600ec1ce4123845e122c24183190466) (ReplayFast.packedGroup 6 0x288471181b709d50a8e7138e4b03360f841518361022511a629085bb097d0aae08c84fa839715fc7258293081a14842928e27026a38e40e540558b460482026ca2302da13f41558055009911761de8486862f0c5c198435388d60d4c236439583aa100c1a9c2c106a50ca671a8a231c9639347218e45096238e4234845c83b7367c50e8521065237246e5839b078e0e540ed817889e704646d3841b1b7a0f5c09b84f28a0b103413281190a0913ee20d84fa89c7103413284f0897f107c27144b79c4e04d425f84b709bf0f5c26f41c79ac210040e383e28a0b106c29784fb87ae13ce2bf80e51c961072073c0e707ee0d92278c5250a5e13ae20d857f09c70f5c72584df8226107614983608243374c0904135826a107226dc1351c79135e28c841c897f146471e44a99b863762207cdc1081d0fb66e08dd885930b241f642c385920b0a1ebce7d07ad0f8673e83e086c339f41b044959cfe0f5a244ce7f06c110f621e8a208247230409140298052285a1a1c189068501860308a1a88cf12a451241f3892a2872031c06303e510ae1ad842a845308a450b4245848a285a19fc33f1449032616380c881a7122406942c7822a0b1a12cc46712de03ec12c41579436352c0ab447d927605ea0a2c2fd1aa900a604880290289110607a84268297285c0b6814a8017002c22040ef8082124407784be842f352c50d8d610582085a0abcd55051d01c650985e100e2055a236c46b08fa11b226acbe10cca2f7a269c041092228ca265cd61047e0b0426f43bd9ac2087c1de43579aae35a40554255944213641ab4077838e137a00fccaf04aa32b200ec01f003a09e200bc07300ee0e4a00ac015002e09e21dec54b038e12ea1a8ca2509420fd41de42a19a960d44150846c897f390c722804109de25b425f41c9894206240e444778942101423b400582aa001221ec4d3087911de0c4847682c305841d8415780e6055a17ecc9905fa285a264ce431c8a01044b684e2800b1f4c00241f78bde1322095ca1d10ba07da032c12b00c913264fc834084b306f412c44bb9aaa12e218bcdbd062d0bf62d682fc85ab0a8416a44b988ae11ca25aca250a7e0e62152ca25080a0a9213aca2507f612ea0baccc504ea330a022ca17002a0112036c91102ea01b2211c7ed084511e612d8597114a22621a0c86f070908fe19582b31a9a286c2cf823f022d08ee510823b0681037606e8478896709244d943b397660eca12cc2590af5081e50b8c990422081a22ec45d1c4d0bf66508221842215aa025ca23093e0bf2008c3570095003e5128011001e063411041f783ee2872254c483094f064c19f44a38ade0cfa24ec29b0b520acc6b0859f031e045a24dca190dde0f120abc15714250e16488838488a30cac2d481290369108e3df8422822328542b284510221125648e8522876728545e483b308f11246721896d1c8911de245847684f309e428e440383aa11f4201444b8bc21e5c225448f9876045206ecc4b01b911ce2a5847308fb160c6b4428183220a24140419f943a21ac2d3403f833e00fa23ccc3b058d0d0651083f5068106e624181b8822b045426b857509f60a6a0edc2b303b616a222ec4f10812374a1ffc51b1425048e46285a50245095e1fb8364848b0abc12b808f04890ee627e81ed077108e6512848b0471043650b8c9904223284086437986f202c206ec0dd18a615d461d858c840328743e489cf040211721f4c3e907fd03b616483f705860d9407644739b0a15e2236cd850b1d100e6c2840288d7360c2c7436d8a8a0db222bc5451add0f8e1f1836c88ab0f8c6b7405180a23242005c0510015035606a8c8e87ef035464842c981aa002a064c0c905910cae064832a858f03246464115822a0b1a1f2c11507c90006027800084430884512418b831628620f9c06703e50ef61de8a24866f0cdc512437d86fa289a19dc33b14350ec61fb83b083ff03040ff426184c2284a02dc94500b5009e062802684ff1fc413f4451812a01fa1c2c7ef07090ffe16183fe81db16cc07643ff87fe03b2220ca17193208441f640dd81ba0f921c8ca17193208441c842fd94460fd417e424990ba287a0bcc179143507fe1af82488177111405d408d83da12a203ac075011a0d7c0ff8526884f286422483c48797289425082c484e317ec4fc8270839f073c51343bd8906062416b401998ba317c00c86df0b0d02ae05585ae81e71a9c16b400d8022003409f80f2877313741c7c40509910b562d782d50b060ee214eca1d10ba132a10dca1d00f6086a069c4eb053a0ef4069422185ba0882130c38f04c1063e5f08bdf0252063c19240eb8a7209d4075425584aa285a1b8ca25144e07b40b28a22839f10140e742e985d202ca11aca1d046a00ea17bc56505ed08d607c823484bf0b641b841438796050a0d3ca19034e097a1ffc3650b65062e144818a87e7125c24e8a3086ab156419541d985b20f2c25981d8869313cc512407d869201f21a2c3551b910bf651182fd08aa0d121b6c3f307fe160c6b641118222285214dc11505350bde49d864885a31f4c0bd41038a26040a030c36d108a154c168405f8aee0bda02dc05f00c2019c381805a88230bcc50b406d8fde01b219bc193066d0e466528cba824f25944b58a328153049c1c880a8851f358416085b884eb031c50f426b9906)))) (q (q (q (ReplayFast.packedGroup 6 0x4dc09c80591bbe1fbc72984fb13761f240308037013213bc0364059859604dc09c8e350a4216ec20f80591ca604d2036ce2109d501665108e23036e0a8a02aca1905e6285a008ca2107ea13b40248129025e120c0084001944a000450e8a23144e13741d68a1680030004512401b8bc21e5c0fc40159766284c0be85a880030004511401398962ecc14d8a1704223264641801a8003287c02c821b00aa28542b280150f2e0af450985ef1ca638d40ac89f9143a24dc1dd8d9f18962ecc5e484f50092330c50b82111906123c6458c99194215ac03681f51b4e0174280801309de35341f280d506ca04341de82c3023e071c0eb83630416287417680a90001082e7108db3081e36f425481f10555006e0ed801a80ab056402c801513f228745098a1f03ee35346cf8c831766123c64583e501aa0d940868a1704223264650821b198615ac1de82c3023e071c0eb8db3081e004c6b08c4b06c607fc61d805d00020a6c71081f51b4e36f4254811903e2394c71a857f083e0f5c07283610526392c7268e431c8a12c400c8e3901f606f41038e27081201520f8cd61190604dc1058dc91b960e6c1e388d7064a07c210dc4e902b3016400a8a13143607dc50f406d84fe27e403687030abd00de1fa84bc802b00545114001891628741dd84ed07ea0b34176813f015e00dc0ac8001070507ee6b08d4d091e322c650856b1aaa35a462585af069e063c02441f98b62192c17b41f59ac235346aa8d69142e084464c8c83069d076e50b82111932320c5d98a13040e0acc0bec49906561144039829081af30ec195409d9b4e09941e4852f0a420382018c52101ad005650e801506c6285a00acd9f17660f9464180d5091e027466183e906ca16cc0e381d71b66287c6ef8059002628746b08c8b1896284c0ed83bb0916285c64c821100ba32842b583bd081e394c19f8193070e057c0a0813f142a2f242a1803109ea1e5c1808501009230ec22884ef05660d5c6ab8da71ad236f4254852f027205f42a685091c6a00520bece3502f9076e50f8db3013a285c1088013190632647298d9f17660f9406a848f19860fa41b285b3038e075c10b840f1bbe322c650856b02ae369c6de84a90a5e04e40fa8d9f19862ecc2478c8b194215ac0ab8da71b7a312c0ed8c3b053507d671a80d781c216ec71080d7097d05f610e84ef08d1038671384db02fa0ca426f409d943a02741b18a16813b36cc50f8ddf00b2004c6cf8c831766123c64583e501aa0d941618a131ca6027450a85650bc21e5c49d810d060201ac0d0811f038e13bc2db81d7032213a450d8217067e108c2078483057238d4710805b09e20874243409d85e6285a02cca2501c2287450c8a2703ea016404e418b840e062a0f8c1b5040e167a08bc117093208fa0d4cd611ad20a3c1a7401b989606a400d849c83533584625859f085a127200ace210029066e09784d500f904d629781390a4216ec09a841f036e0f5c7108113065210720c5c357048103860cd80e080470c8c011818a833728642748a22819307e461d80c8831706a411640779ac201dc08b40e181c228920bece35083d03860c58e2117660f9464180d5091e0d9466285b31b3e085c50d83e9038e075c50c80131916312c509819b12221fbc0308a170422079c0f88a151792159427a85e3126e012407080df0b0a025432784ef1ca63264650856b02ae369c50f8a1b126e178c2b287ef1b3e2874641834102fa05c425289ed13e6126471a8345040e1034132817902320f2409b84ea83e328641798a16839b288c71a828509d5066e0c58e2117660f9464180d5091e0d9466285b31b3e085c1f481c703ae28640098a1d1916284c6ef8a170422079c0cd819106ee00d406f8c99194215ac0ab8da7143e150c50a893b02fa01ac71a830109de394c285419b9432285c0f381768317289450c819109060cfc511414f8c96053a06bc1b71445033651084ed06d6288a05dc009011d00d650c828901ad004e0098a27143a0d745128a21144e0fec0e681fb09060b9422283388027004c5108a1d09da0dac5114013944a288c5098035143a312c5d98c3b0536367c1f28c8301aa2884009841319860fa41b285b3038e075c50b818b142a2f2427a8c99019207e4729819a806b289450c8013143a288427680cb019a0b74241815d05ca0644144814903e202ec175803483f3088450b417d94460d8c50b40a9943a0d7c10d4015881e367c28584f11b4e121c2d7801500f9004e0098a1d144213b41b58a22802728845128013144e0fec50e82e506ba07e40c982748027285c5128bb307ca320c06a83651446287c50e8a2105ca004c0db82111b3e286c1608d611a962ecc1f28c8301aa0b0c1f8840103ae388c50981f706c6377c1988cc30b66085c61d818b142a2f2427a80c90ad6394c0ab8da70a1d023e0698a2109060a5c02e82e502ba13b40ff8445015e009c1a58231011e02041118295015205f2287ce350a15062e510805d05ca07fc23380ae802713b450c81e70026062a0cdcd9f02ae369c10b8a1f144206dc50d81f71bbe36cc0cd433194420fd425e419b9c6a388c5108c83081e36f429284a9083614bc2bf8e4b0662066c71381db003d0f0e20f83c28a1736cc2078dbd095213c209ac52f027204d42dd83d71c961074089405180a20d9227dce351446) (ReplayFast.packedGroup 6 0xefc19f830b092e15bc4fc89f513de264c0a9838f076e133c0ca83f314ae001c03240c38092285c5108a23011b0ec451284830ade0cfa024cbb307ca320c06a848f06ca0b0c645810d023e071c64c8ca1142e08447298a251426000402a8d611896288c04689bb06fa377c50f82cb10ba0c3c1888e3513de030c50f8001011a38d402a803906fa288c5128a130002015442e82cb1bbe26ec5d983e51906035424783650586322c086811f038e32646508a170422394c6b08c4b05e601742458cc3067e15ac0c9821f072a057c6ce8453077a10346d980bb090e2f2c29785e103f204e40188c3b056236f414d80488187286c6a582c10f9215cc61d81d501320bcc14d8cc30ad6055c1a9840d1b6602ec2438bcb0a5e04e40188dbd1b5205e41038c5d18be0ac437086db018605fa067c4f11b66121a046ca231426000402a8a17144a00245d983e51906035424783650586322c086811f038e3264650821105e6023c6618d9d0ad6075c1de8a1f019e2ecc1f28c8301aa123c1b282c31916043408f81c7142e288c5128a1300020154004808f1b3a075c64c8ca104220bcc661856b077a287c165840d00720232067ca1b02ae07dc6d38ddf144206dc72980a8811b289451083f5036e388c72984af061627e46ef8e3509e236cc24340579906121c1f68dc91b960e6c6de88e3036a01260dc8da68073285c5128a130002015406f8799159e1e2c02b81610492287c5118363007227e44f7899300ca02ca01cc0011426015402b8161143e285c5128a2306c626ec12484050f161e6425981a914361544509800100aa1e643c5805702c2092450f8a17144a07b45118363137612cc0d48a1b1a9a38d41658db317660f9464180d5091e0d941618c8b021a047c0e38d9d03ae102c27e816701be011413c8453080a1e5c5e58c99194208447298d611896330c2b583bd090e35546b485af0092369c48584711b7a0e8c61d8117026e0ac41df849d1c4204e411a83c70afe184c09083c317c200e2024ca171ac2320c5d9848f1916326465082110ad600041658a2506c636741f280d506ca04341de82c3023e071c0eb82491376121c6ef852f19062ecc2478c8b1932328450b82110ad6284c2298d9d09fa2894202800903da394c625832109160efc19f84970ade02340a9838f1c42138426783a302620e5c15880490316072a059c9bb143609fc48e87c9098e067c0b1837912e6016c0d7855308bd019650b8a2500ba07b427e804502ce10140048a1f0642122c1df833f08ea125c2b7819302a60e3c1db84cf032a0fcc049809101e2033c11c80d90886048c16d86cb074a02cc2b3831d0636077403241a993ae26ec13f891d0f920c540c084c7033e058c44e88a106f225e441a805b0b0105860008057137601543cb8bcb06fa287c6d9830f144638d43ab8cc3017700041658d6119062ecc2478c8b07ca03541b2810d1932328450b82110ad6087c161811f038e0e542058ddf1ca6289402a8c4b00ba02ec50b8a2500ba00041658d6119062ecc2478c8b07ca03541b2810d19323284108856b043e0b0c08f81c7072a102c6ef8e531426312c26a84ab0092081c6ab81a906a6121c2978139006236f46d38da91b3a05e424584a702bd02ee05d82cb1ac22ecc2478c8b194215ac10f83e501aa0d94161811f038e0e54205885d1bbe26ec7298a251426122c19f819302be36741de84870a5e04e40188dbd1b4e07ec48e87c9084602940cf805b057102ee0ab8c3b06a60a6c24381db0a5e05e409c84ad0061015e06f8a251446015c02a816113f2377c0008bb30eae288c50f82cb1b66289466180bb090e14bc7118d611906123c64583e501aa0d940868c991942285c108856b043e0b0c08f81c7072a102c2928e5309f502ee641848f19160f9406a8365021a32646508a17042215ac05d41b9840e0d5a0d0c4cb1b51058606f8a251446015c510800100aa289451181b7142e002450f82cb1b66388c3cb8bcb0f161e645d983e51906035424783650586322c086811f038e326465082111ca635846258277061e275c4dc8e350716058450b82f314490586661856b043e0e5461d840b011e0a6c6ce81db0a96355c24381a909e5015e510848300ad02ee1de80bb1b39046e0908224822f01740b08193005a06e202bca1700ba28841fa81ed0986131427e83b104aa058402b80450ade009c059405580aa289207bca15016a0bd42d885430a52068202ac0011432284c02a8a23014306442748a1b123a154c0e8833e80ab000402a8117142628640c889bb01ee288c274833f143608bc241891d0f92124c0cf811b0142131a0bec5970a05056643283128007000c17a4117822e289209aca21090204a409782e90475045e5118a21090628640c8833e81af0ef46ef8e2302ae287c6d382cb081a0994292852f1c4628840db84d71c6a15fc7258db3062d02960aa80a480ab015451240ab9a9a358462581168153388c5108a1f1b660b2c20584871b7a14942978521096d01b671a84f080b3286c25884ef02de154c1ce831e80ab288c50b83631426000450c8a1f1b66015450a8a17198a2ecc6418bc9193213d406b821105660b2c6b083e501aa123c1b285b3191632841ac821f07d2071c1ca840b1aae35a40558353090e01642748a1880b321741658a1b02f224746d48e351b7a)) (q (ReplayFast.packedGroup 6 0x32845098013142a13d45e4835506b2087c161811f038e0e540008a1f00aa288c2748cc305660d5c1a98a251ca6288471183f5036e070c6ce8da7007227e46ef80a88073284c50a893b035616dc42e82cb1ac22ecc2478c8b194213d45e4835506b2087c1f280d506ca0b0c08f81c7072a178471a85050047377c48584e70076019c0d340139426000402a80390e0a1c0c0098249134a008c50d8063143d008e0118013142e288c27e8a25080a284c0008055001235845d98c831932084401c808f0e0a1c0c4d2824903de2b6450f80631a9a35546b4848f19160f9406a8365021a00ec2468d9d077a0b2c4c7821f0586047c0e3839505e60234245805d00ca0efc710833f092e064c2b782a71b66054c26784e108320e8c12283971c6a0222011ca25142600040098a23080a285c01c8249131e01ba009c0550072284c0248013143602cc50f40139ac22ecc6418a13000201545128c99142e084401c808f0092287c0598d4d1aaa35a456c87050e06217401d8ddf0596288c2478c8b07ca03541b2810d043e0b0c08f81c7072a394c179806506a610346d984870a5e04e40458dbd1b4e36a46ce8c3b1426000402a83bb144a034c50b81ff05e6330c02e848b007202cc6a68ad90e0a1c0c42e803b001226ec0f78d6118962ecc14d8013179617843cb81f9008a017c0ec8943084a112423f80b7053e02bc09f82db05c210ac011843f05ad01160f78a171906059c05d859f040e06d41288045010203fc087822706f60eba05dc1ef142e35d413c824f048a020414384e5044d01966618d6118962ecc032834e81671c0c382809188460ae2045c2cb0a420892024cd6119062ecc2478c8b07ca03541b2810d1426000402a8a251932285c1088039011e087c161811f038e0e54381870515b2288471180491436055c13f835309f2288c71a8a1f059600ec045408f891e322c650856b0822330a032cc3b0535018e15c87d500c50126509800100aa00e4381870515b22ecc1f28c8301aa123c1b282c31916043408f81c71932328450b8a1f0596217401d8a23144a28840db8e230422394c17980cd08ce01746618d9d1c6a15ac0eb83bd1b66103402b403b8bde242c18c4039942e284c000805500720b64024898b011e25144a183b5060602445128a130002015401c82d9009212bc5d983e51906035424783650586322c086811f038e285c4c5899d0492023c1da83031b3a075c4a18945038238d45118a1f0596326465082111ac2312c61d82f3011a01941df829b19860bc415d8e210f321e2c01d856b0f062f2c6d980f9077a076c26383571182134c044890b09ce067c2124091943624743e4819f0571023e0248a17144202345114089890e394c6ef848d0a5e367412081ca80df288451283d5043213640f6803b04c608f42b782df04720f44048808900dd022e0db840d1bbe394c06740579bbe057c2788d9d08b9012601c8a17144a284c000805505e6330c02489451286288c71a81c101860004509805519062ecc2478c8b07ca03541b2810d007232646508a17042228941798cc30ad6358410f82c3023e071c1ca80b30092312c4a28943038230ec14d8a1f10ba0b2c2458a2300ba38d44dd82d91ca612bc19c83bf0616068c0c9820513f227d44f7877b02be377c6ce8453077a103402b8a251426000402a8a171446017424582d90672064c0af89451286070417984af03461dec1df820510ba38d44dd8cc312a2131c6d981230176023c36440579c4236cc05d8057179613c42b2893b03f203bc02084d30116058c29540c394360ae42cb8a1f03ee0be45e58db3017502e671a8bb3142614bc2bf841f07ae03941b082931c960ca47218e45096200646de896f05220682047c565179501266b08c831766123c64583e501aa0d940868c991942285c1088a130002015451282f3198615ac10f82c3023e071c1ca8e531442287c0478a171426000402a8a2505e6287c165803905b202cc257830b13f20124511408f9436055c0fb83531bbe288c004808f036e36746d380a88167287c0598e35144601543cb8bcb1426285c51282f31986030c0008a1f10ba284c01c80b3128a01544a181c11c6a288c4dd87971796037c50b8a2505e6330c16c83bf1b6602ec4fc890b09ce078c18383dd0172165c12d8239012622941148237088610aa061ca1b03ee36cc05d40b39ac2320c5d9848f19160f9406a8365021a32646508a170422284c0008055144a0bcc661856b043e0b0c08f81c7072a394c51080b31436055c1a98a230012023c0db8d9d1b4e287c0fb8ddf015102ce0008039143e0b2c51180491ac2320c5d9848f19160f9406a8365021a32646508a170422284c0008055144a0bcc661856b043e0b0c08f81c7072a00e416c81c31b3a0ef450f82cb081a388c3cb8bcb1ca6312c4fc81f71a9a07ec61d8db30026369c14d84871b7a0f1c08c81f1023501265108a2505b206dc50b8d6119062ecc2478c8b07ca03541b2810d1932328410882f3198615ac10f82c3023e071c1ca81c31b3a0ef42068e231ca6377c6d984871c6a13c201cca130002015401c80490186287c4dd8a250492285c1798a2306c6019450d827f123a1f24211819f06f2112402d830b08be27d44f7855d0aa602cc0d786d90299019650b84fd144a101400482f303da09242458321095e) (ReplayFast.packedGroup 6 0x42c5e48c99142e076c1358cc302ea317462f81df036a0a2414080e303ca020412582b5038901fe1ef849f00d101e650e885d13760292034c0e3077e0304062853e80cb2bc4183404386b60bfa01ac0891b7a02e2007c00f1432288c0218001030a289401a84a107d6080a021ca23143228940c8803507d6010a030cdbd0a5e148409c85bb097d00465d98c4b0021005e2a584bb003a005c05e82fc80230044051403d9766284c08582fc801f00f450c8a25001e11841fe852d006900f65098a1b144228640378a27007a28940c88e351446394c16c8a1700d2287c4888e21198a352c5d983e5014201e46b082c10fde24bc04d806113da27cc4c88177142a03d42b2842500fe12942a784ef02e2098461d84990ca2193c266811501ce042c1a281270e8e034407685b305fa231420085731aaa055c6cf81d500ca369c0428089023213ac09b8db31b7901e650c8a250322010a01eca1700de289c0348a1f1426286c5108911137a28645128191014200f45118a251432064402183eb006900f63f7892f0846026c03089ed13e605dc50a80f50aca01fc25281710d0201e401e896b099a16143c786b7030213fa03fc07f0a2e0252050ca190a86178c237409b944e108c43783850bda17a428683e680d3288c51280351426286c0378a21142e05dc50f80bf1ca6326450a8e350582358427a8bc90136377c7108cc51a962ecc1f285430166312c24783b300a203b465085b30802040c2b98d5502ae0e546b4835300d212c424c850b1b5202dc0bc40699ca6289c5108a13142a28942b2893b1bbe286403480bb1b3e217405083d880e701cc28540c3944e1fc40d8850d02f622b44588310817f026c50c8a250322010a05dca211426285471083930b5e369c28584ef00d6118c3d1878f099102e629780e08167066450c402f9c8606fc219802e813728645128a2307d600d2046ce21144236a40448dbd0a5e038429082fb013501fe0598a1280df01bc50b808d144501be50d8a21142601fc50f8201142e2894511806f039d02de61d829880df28840378a2306ba0ee2059c59b029d02c60bc8291053101ce5d98da902f20acc61d832a80d301a403980f68157287448e812a80df28742d0806e8153284c2f083fe81472ecc2478a1301ba16b45f08bdf0252198c0da409b87920f4a044c0a3095102166d9840e80ff288c512820d080a08240004077998605d4137406f943a09240f9406799060322032c45508e5008e0118a2306a2288202fcbb31876045202cc1590e0a05f202ac0d5058500de51083f5090204a426a812f026a08ec07c8036809311b401c4021853e120c0ae81ef0aae08ac50b8021046100e620784f10a1610bc2434037943a02fc0ad815502d5008e5128001144628841fa849f077d00565d98037142500166258bb318760a6c00a40018092286c0008a1f0596312c5d98a13004630ec14d83e51906035424783650586352c1f88d61058210043e4891d000a289c6458a17193204340f68ca10ae6075451181bb1b3a085c2068db3090e2894022840502ca055c083856f1b4e036c6de8059026e38d401c4049800a289450b8a23144e10140f680490201005661d80148093122c25140458422320c2b583591986021400a40399ca6289c09c841b06e212542b7811304ea12247108464806f28545e484f506a9008e5128a23000a289c51083fb09b2130c2418a27064e0ce421b856f0741004e4f78314800b2894509800100aa35846418bb3091e322c1f280d506ca0b0c50b8c99021a0844650811f038e004c50a8bc909ea17843cb835506b2087c1ca80050492008c50d827f123a09c450f806b127606ac51185b706c600e44dd8423006e117a01cca2514460d8c6ce8e5301ad00de02d80b0804728940028001049201540098a150f2e284c2f08a17004628844dd8a1f1276288c2028363095e114c0888205077d008e5128249142a1e5c2f0856507f612042848a1f07aa12bc04d806b02d2264c4cb844a800b01540098a150f2e284c2f085650002001450d827f143e2174210893b0c9e19440d585b7004626ec0598333084a27bc188817f116225e423e4023800a286c0098a15143e38d45118a1300aa000416582711bbe35846418bb3091e322c1f280d506ca043450b82111932328427a8bc906aa0d6410f815706a60b0c08f81c7072a394c5128a211c46147c2718da902f20acc01b8cc2800b288c509801300aa285450f893b0bc21e5c0fc806b0aca108400082cb144a35846418bb3091e322c1f280d506ca043450b82111932328427a8bc906aa0d6410f82c3023e071c1ca8e5309d2122c66182b318760d5c1a9840d007213bc00289f91bbe0cfc1c38e351b66121c29784f1027200c47108dbd0a1236a403f82d101550016509800100aa288c2748013142a287c49d81ab0b6e21742f08023143e000401c8d6119062ecc2478c8b07ca03541b2810d142e084464c8ca11426004c50a84f517920d541ac821f0586047c0e383950596015451184e919860acc1ab8353081a30ec512848b0bc21e5c0fc806b1ca6312c0228d9d1b66121c2978139011602e46de8e211b520fd40ae82ed09da01dc055843109320ac43e4816f08b20012022c0010596369c132852f0272022c6d98dbc807335846418bb3091e322c1f280d506ca043450b82111932))) (q (q (ReplayFast.packedGroup 6 0x11c6a5808719862ecc1f28c8301aa0e442d980671ac215cc02a81ad07c6286c16081d50046284c0378a25144600047298a170422003c0f481eb1932377c50a8bc909ea17843cb801b00be30ec195806b00ee074c01e82b309de38846aa8157054201ca023ca25031208241b78047067d019e0078a1703d6289403780231426288c24f806700db289c50d8a1d0f9224744dd819f10ba124c512809100b601e40b783bf0aa60c7c20384450691019e5128a2300fe019a032ca27123a21744dd87c907de01942f3847880cf28947298bb307ca320c02a8d4b010e330c0d680d5072216cc1f18a271bbe01bc0118a1b142628545e484f50bc21e5c0358c3b0216019c0ed8d55048e115c201846d00da28746ce80790596369c2588a231c6a138c0248e2080db003c50b81e903d628945118e35093e01b4710808719862ecc1f28c8301aa0e442d98a13142a13d45e48c3b0216019c6a58d5508ae286c0ed824700aa06b41f1840300de1e5c2f0806b1ca6377c01182c1003613bc01c4087801e079c50b406f801e28640f38a1680cb289c032830c801f003c512406983ee289a008ca2703ee287a007ca13001e00440378a27143607dc50f402780ba0222008ca1f004e004450e806f1436367450b8a21144606dc71a8e5300d2021c1608d611c46377c6a58bb30596123c028800b07e210040eb82f3198616cc10b840d09e236cc2434011943e021c511802714420fd40db8e3500de289c0078e53143601a41608d610046284c7118ddf1a962ecc2418351091e014400583f10802004404382f3142d004666185b30ae607540468bcb00223554017408d8dde03d449d8565078a109c07987d50fda1132044c1ff00ed004664c80111942040a043c0270046286c0078a1300d228840378a27143e0206241877d142a17843cb8a2307ea0d0c0408205051603cc0d14081942a15943cb85e101ea24ec23e87d30faa11240884069804e28845118049893e0fd41df404783fe05b415f853f069a011c0d981c8804f288c71a8026807336cc50f846b007100be6d98a1f051e0122013c069143e01bc007802f1436284c100807f1ac2352c5d983e5187604541fb82c304ae0fc41608401144e108c50b80091ca626f43778c991b66377c10880d300ba0bcc0ff8cc30b6615cc0ea8441179601dc71080270ad632841638be117be04a40cd812f09aa198c09981b5081606fc2d684f10536121c62582170312128419a825f1b3e0d240988549123a21742d08535087a13dc2728172804f287c037800f005e286c5098201142e017403481ff00ee289c377807f08460bcc2208bcb058235846a58bb307ca30ec08a83f70586095c1f88401198616cc2b981d51ca632646ef8d5502ae0d4c0138c4b00e101de1fa84670906057427683bf015e04fc2148439051901c66d9840f143e2ecc5098e21009214947218e45003212c4046896f016101a650f806f001e00bc51389bd0dde284c50d8a150bc21e5c07a807100d601a45098a1b00de289c0078a1f005e127c1df82d907ea00d2034c27f0846159449d8091084a109c0ce805b0cfe06440b8808701861f1419f83f5046500d650a80f50f2e17844de86ef08461594048842700b619fc0c880870692029a017ca231a962ecc1f28c3b022a0fdc161825707e2320c645810d07c632646508a17042236cc50f8ddf00de00d41798cc30ad6355422b840300d200040ab835106a6394c710840f0a4a00bc6a58c99176630ec08a8c831916328450b8211006a0bcc661856b1aaa0f9412b810d08ae0fdc16183f107c6100c034815706a601bc00081ff1c6a009a017ca1d1b3a0b2c6d384871c6a36f42978030804f0d447108e53142e0afc0b681891b66287c6ef8209007214fc013802e80d3352c64c8bb3187604546418c8b1942285c108803505e6330c2b58d5507ca095c086845707ee0b0c1f883e3080636cc50f800f00de01a4509406d87f20cdc0574069893e377c0348d9d143a38d451389bb14361f2442e80990596352c50b84bb081e121c72983bf07ea076471084f11c860e5c21a824280d30f7c24f8068806b352c5d983e5187604541fb82c304ae0fc46418c8b021a0f8c64c8ca1142e36cc50f8ddf001e01bc5098a15021617843cb804500d6355422b84030112352c64c8bb3187604546418c8b1942285c509810b008a35541f28257021a115c1fb82c307e20f8c201800f142a178450f879700d62f246d98ddf00de289c50d849f1ca60efc1fa8e21006a36746cf89bb0f92217404c84ef1c6a012412381db010201dc6254035801e127c0378a27077e0fd47108e531a9632645d98c3b022a320c6458ca1142e284c08580451aaa0f9412b810d08ae0fdc16183f107c6100c50a85e1143e1e5c0358db31bbe286c25d840f00da32645d98c3b022a320c6458ca1142e284c08580451a960f9412b810d0976003c6aa8a150f2e17845e48a1b006a369c12381db02ea01dc0718c4b00a6020201acddf093e01bc1df83f51c42352c64c8bb3187604546418c8b1942285c509810b008a35541f28257021a115c1fb82c307e20f8c2018db3081e14947298a1f1b7a00d42908dc91b960e6c46b83971c6a142a036ca1d00f20b2c258806c811300040ab801b06a238d41a98e5309de388401c406d890e01b2040c0d31426285427a8c3b1766) (ReplayFast.packedGroup 6 0x1c5d983e5190603541c880551446002c2748cc30b66047c6a683e303ae10346ef8e5304ca14bc09d808b1b6636f2007c16d057e061c0a184b4801b2894003800b001a000451184a10589003650b800b1446009c02e800d03fe0062006ca15000e2ecc1f28c8301aa0e4400b848f1916043402a811f1896289c5118a1f007a285c61d829b19323284022836d0f2e284c2f0800b0916009c1dd80231c6a2f24035801d003e01f42c3802f03de1c14381802100160eec003803d143e288c50980c703220a0415a82a9004a01a4071800d0752003c1ba82e706e616f2012c39f0512034c24583bb067604f4015807509ca00d419e80248043330c08281db1aae115c20180310f2e17840828a270e0601ac2c3807d00d2353419d82d5004211b47108db3010a121c08c841b005a36f409b857f1c960f8407283611ca60a4a018cddf0062012c01040319c4200c40038023007a287c5138091142500c66a682d508da36cc04284870a4a14bc20d857f1c960f8407283611ca60a4a017c01d007a284c2f0800b144613a415d4019888a0062016cda700b2367a012c02d03c1007e0038a27143e00f4509800b0916008c019801f0e0a1c0c048401f8016122c019801d007a1e5c50985e11446285c02e8a1f057603ac01f80690281007601e8a230016122c353833e803307fc012401782a2002a003cbb307ca002c5118051000e2884024848f07ee0b0c6258a2507ea0f5424083cf036e388c01e8a270dde284c3be805b00262f2c0328a1d1382168450f885d059636746618e53008e38d423382631b6630ec14d80a30a0e16cc08f81c703ae102c02b8037023a31742558499034a0554055802e800f001c0058051144636cc50f8065143a0b2c6ce805b1986284c1008d4d17660f94024848f07ee0b0c0d6803d144e1bbc3be80131796312c61d829b0146141c2d983e303ae102c1e78d610ae621744e084531bbe394c71a8c99002e328424381030a5e355409c80311ad236f46d385af04ba00740c780ac800f019450f8a1304023534511803d144e1bbc3be800b144a014402d80131796287442e8d9d1986394c0238e3517660f947108c3b0796122c08a8c4b067e0fdc14d86a7031a064c16180a3035a141c2d983e303ae001c16c8943128a09cc08481c11ac227bc4fa82d30ae632643c580171942040c00c8e4509a6252c48b856880330b2c2068042800f01946ce805b1986287c50982011a9a2ecc1f28c3b022a0fdc16181ad144600f451386ef0efa002c512805100262f2c1e58c4b0536028c28385b307c6075c245833f032606347108a1d1382168442e82cb1bbe394c0238e350a7a156c4f789f5142e32644eb80091942040c25d8d55081a149400c8a2509160cfc0c68a2710ba0b2c6ef8e5307be09cc20382df1b66166422d83ab090e23041e084f1000e0a1200ccd611ad2019c7218e450082006425880fb013e06f40fe85af003e0272033c40d008501960058051008e288c1dd815306b60d7c02fca250916111419f405b801613a45114051944a284c01e8a270dde287c00582e30aa216d2024ca2507ea10ea023ca13142a289c01e877d0dde288c0238013944a284c00584150d4e004a023c4e90015010e6d98056807b002c50c84e91445003e2458035005a1304197832c800728542b2893b1c8639142588003142a159449d8e431c8a124402084b10b0e25bc136878f02c6134c48b884b001d00d629f8346801b032c006402f87020e22001c96f0005009e1708042803f390c72284b104b1001e00384d28027122c19f401189d2002a007c4cd125a0dfa005c00f142e07b45128a23144e287c01e800f1436284c0098049007a286c0058a130022287c51380811446009c50b4013943a080448e8a21053a085410980128017002c24c8049007a286c0088a131c6a288c50f8a2703ee377c00f8a17058235840078d4b17660f945108e210962016c7298c3b1932024408a82c903ce03d412b8cc3142a0fc42d9805f080215cc62581d505360514017400b942e003c0f68a251446287c509803d001e286c513800b143a0804055891d1442154c14e83f502ba074410a81488017284c50f80490022286c5138a251446285c01e800b004e0202005ca13143e01240088a1b144e07dc6ef8e531c6a285c1608d61007a003c0f78d4b176628842118c99006a312c247800b00a20fc42008c3b0536011c50b81e7001d011e66184410b662f2c2b980a303aa32840818d5502ae11b403840359426286c5138a1f009200f45108a251446285c250818904be0f3402380348093286400781e7142d004e24183f502910046008820d144500460088a250092288a008c011143e289c42e803d1382286c033820f14261df42d0891d001e07bc51087c9040201940098511144a025c2428a2313f227d450b88c3118a020c03f80b503ce285422080a9128625cc26840679432003c0f38a1680232894008820d144500460088a210092288a008ca1b1426019c0088a19001e079c50b40679446287c50e8a27093e019c5098a1b007a01241df807f05b200d2033ca19001e079c50b403d943e285c5098a1b007a01bc00781ed03ee289a01eca23007a2894202820d0412000202fc1e9008d00f60378023001e284c50b81eb144a019c0008a23094201b471a800f142e07a403380011446)) (q (ReplayFast.packedGroup 5 0x2864223849a800308340004005942e000c0028a2506c6288a002ca1f0006288c50b84fd143a002c002814b02da0afc0f6844f055a08a415b809304a6289420284a105de0a94083804d0a8e065c193804f08f60024133841907b604b40a988c903050016001800503da285a002ca23000628942028a1709fa284c0028a1d0002051c083800b091616842a883bf067e15bc0b285b502a60e3411a400580060834511400397660f940038c8301aa00345e48a13142a13d4247836500aa322c086811f1932328450b8211001600f4513800513f2000c1dd8a1f0bc21e5c0358a251ca6377c56c80231c6a288c27483cb0916034c02e8cc30026312c0008015067e15ac1598c3b053e0b3c1e7802703260db46ab8e2100be09a409f8457080601ec20b83a701d2092c02984ef007216bc07e8c5d18be077c13d400397660f940038c8301aa00345098a15091e0d9402a8c8b021a047c64c8ca1142e08445138a1f143a217401189bb1b3a00f42f0879700d600144fc800b144a394c6ef89ef13ea2b6471a8a2309d20f2c2458cc30026000400a82730ad61dec1e782b305b20db47108d5703ae12e40018d4d014a1f2413e84c712e6058a001ca1d0596367416a8da70006138a006c03d144e00144fc800b144600341dd815306be0d6c02f400d800e285c1088bb307ca320c06a83911932008c5098a27143e287442e89bb08a60b2c6ce803d000a27e40058a251bbe288c27483cb091601746618c4b091e000413983e90b66322c1ef83cf080e328471082df0ad636cc2aa836d0746075c158840b0a4a003425c8d57040e30ec14d400d87be28945118a1700ba122c139840705be0eac1e085991b660f3c71080091ca6377c243800d0a5e09340e6400d944a288c50b8009079e388424f83df1ca6377c245805d077e0cfc2038db305be0a0c22284870b320eac014852f07820abc0e64005800e001416c800b144a288c245839904e60002002c03d144e001c011800d143a26ec50f885d060a1c143818e5317660f9464180d5072201540028bc91426123c645810d023e32646508a170422114c1658d9d1c6a288c00584e9198615ac61d836d0216075c0ed8d5709721034092803b00c612c46ef8d4d05aa369c6d9826500c100160038a230016289400282d90732122c1398000800b001c5d983e5190603545138023001a28744dd8a1f007a21741c88a23001613a466185b3144a285c1088c991426114c6ce8305061207bc38187050076018c6a6800f1896023c6aa84bb002e369c16a82b300322f2c002401999862ecc509801b18760ac414d8206800b320c0024017943e003450e82cb1b3a) (ReplayFast.packedGroup 1 0x288c0018a25080a285c005800103da04041b48367047100060018a251446002c23b80010016288c5128003091610140028a151426001c0088a22800f)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x44000008000004090000000000004000000084004000020200010000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x44000008000004090000000000004000000084004000020200010000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x44000008000004090000000000004000000084004000020200010000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [28, 45, 53, 74, 86, 91, 122, 172, 175, 182, 207, 230, 234] 0x44000008000004090000000000004000000084004000020200010000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j9.mp hpred)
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
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j10.mp hpred)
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
