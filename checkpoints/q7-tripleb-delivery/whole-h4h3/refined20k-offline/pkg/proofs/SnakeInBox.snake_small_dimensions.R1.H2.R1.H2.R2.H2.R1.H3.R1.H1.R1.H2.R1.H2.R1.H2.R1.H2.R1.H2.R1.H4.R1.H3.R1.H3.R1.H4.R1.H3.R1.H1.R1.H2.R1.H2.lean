import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x13a66d4d8)) (leaf 0x16e2d459833)) (.fork (leaf 0x1b61ec2d853) (leaf 0x1f23d4798b5))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1aa34c62895)) (.fork (leaf 0x1f61ec3983b) (leaf 0xd1d9c244)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1508f0)) (leaf 0x1aa33462845)) (.fork (leaf 0x1d61b43584b) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x10760740c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x15269d28e)) (leaf 0x1f62f45d8ab)) (.fork (leaf 0x1ca1b432863) (leaf 0x2023f478881))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1a224447889) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1da3746684d)) (.fork (leaf 0x1e61d439863) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1d62b4558a3) (leaf 0x11ee36270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x145683504)) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x10aa13) (leaf 0x2023e47b8d9))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1b235c64859)) (.fork (leaf 0x19224444809) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x185703604)) (leaf 0x1d633c668cb)) (.fork (leaf 0xe21bc3382f) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1d239c64869)) (.fork (leaf 0x10f1a5) (leaf 0x111e1c268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x161ebc296)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xee1a433827) (leaf 0xda1341680d))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023846e8d1)) (.fork (leaf 0x110197) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e2344678c9)) (.fork (leaf 0xfe1dc39857) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1de33c5786f)) (.fork (leaf 0x1da2f45682d) (leaf 0x13d84a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 39 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 46 3 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 42 5 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨(conC h 4 (by decide)),(up h 124 [123, 128, 108] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 60 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(inc h 50 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x142854)) (leaf 0x17a2d459895)) (.fork (leaf 0xc21742681d) (leaf 0x1f23dc6b8b7))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1b235c63857)) (.fork (leaf 0x2022043f879) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x17aeee2a4)) (leaf 0x10d1c7)) (.fork (leaf 0xda1ac3282d) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1c629c51883) (leaf 0x10ce12422))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x15a6ad292)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1ca1d436865) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1151dd)) (.fork (leaf 0x16a2644a893) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1de33c6588f)) (.fork (leaf 0xf21d439865) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x1e23bc758af)) (.fork (leaf 0x15a2ac5282d) (leaf 0x126645274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x14b68f28a)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xd619431823) (leaf 0x1f63cc7587b))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1f63746d89b)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x2bf)) (leaf 0x1da374668cb)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1de3ac5586b)) (.fork (leaf 0x15229c52889) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x168eca29a)) (leaf 0x1c631461883)) (.fork (leaf 0xf21a433865) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1d639c718a3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021e42c839) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x10c159) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1e22c4578ad) (leaf 0x134e6227c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 57 7 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 48 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 44 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(start h 7 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 52 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 5 (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1418d2)) (leaf 0x1762dc598a3)) (.fork (leaf 0xba16c2a84d) (leaf 0x1fa3d4728b5))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xd55a3246)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x176ee62a2)) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x14227c48821) (leaf 0x10a60d264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1566a5290)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xea1a432845) (leaf 0x4f01e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x12e25449883) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1e61cc29833) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1d62ec578ab) (leaf 0x122e3e272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x148689510)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (leaf 0x10613f) (leaf 0x1f23646a859)) (.fork (leaf 0x15623c45883) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x18c7112ae)) (leaf 0x1d633c658c3)) (.fork (leaf 0xde1ac2782f) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x109151) (leaf 0x1da3ac7186b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1656c3298)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xda19416825))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1722844c889) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1e2344668c9)) (.fork (leaf 0xfe1dc2b837) (leaf 0xc658523e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1ee3d479873)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x13e8cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 56 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 47 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(filled h 14 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(prev h 43 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 62 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 51 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x14267d4f8)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0x1fe3dc738b7))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee35c63857)) (.fork (leaf 0x12622c41803) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x180efa2a8)) (leaf 0x1a232462889)) (.fork (leaf 0xda1942682d) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1348b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x15e6b5568)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x14620c11803))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ae27c4c897) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ea1d432855) (leaf 0x11d88a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1da2c45688d) (leaf 0x12a64d276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1468dc)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1c61cc33863) (leaf 0x2023f47d8bd))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f636c6985b)) (.fork (leaf 0x15e27c4788b) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1da3446688d)) (.fork (leaf 0x1021c434831) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1d22c454889) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x16c6d129c)) (leaf 0x1ca324628c3)) (.fork (leaf 0x1d21c434865) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1ca38c62865)) (.fork (leaf 0x13e26c4b88f) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1ec3983b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1622bc48831) (leaf 0x137e6827e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 41 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 59 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 49 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(inc h 53 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x13b66f4dc)) (leaf 0x1762d459833)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1b235462895)) (.fork (leaf 0x102a03) (leaf 0x123816)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x173ee02a0)) (leaf 0x1ae324638c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1c22844f899) (leaf 0x10960b264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1546a128e)) (leaf 0x1762cc5583b)) (.fork (leaf 0x1ca19431825) (leaf 0x85))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1c23746d8d5)) (.fork (leaf 0x16228448889) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1e61dc39833) (leaf 0x11a804))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1d62b45588b) (leaf 0x1398c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x146685508)) (leaf 0x1ee2dc59897)) (.fork (leaf 0x1021842e851) (leaf 0x1fa3ec798eb))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1c23646a859)) (.fork (leaf 0x11e23445883) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x188f0a2ac)) (leaf 0x1d636c668cb)) (.fork (leaf 0xde1ac3382f) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1d239464869)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x11361f26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x14c868)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ce1bc33863) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1d639c728e3)) (.fork (leaf 0x1b22644b889) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1e234467891)) (.fork (leaf 0x1ee1dc39867) (leaf 0xc4581300))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x2023c4748d1)) (.fork (leaf 0x17e2bc4782f) (leaf 0x13065927a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 39 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 55 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(inc h 46 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(prev h 42 7 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(inc h 61 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x14167b4f4)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xfa1742a81d) (leaf 0x1ee3cc738d7))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ae34c63857)) (.fork (leaf 0x2022043e841) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x17def42a6)) (leaf 0x19231c62889)) (.fork (leaf 0xe21b43282d) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x15a2a4528a3) (leaf 0x10de14426))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x15ceb2294)) (leaf 0x17a2d45683d)) (.fork (leaf 0x1ca1d432825) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xea1cc32855) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1622b45282d) (leaf 0x128649276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x14ce92522)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xd619c31843) (leaf 0x1f63ac6d87b))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1be36c6985b)) (.fork (leaf 0x13e2444788b) (leaf 0xe75c738c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1a23346284d)) (.fork (leaf 0x10a16f) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1d638c5586b)) (.fork (leaf 0x1622a452889) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x14e86c)) (leaf 0x1c634c61883)) (.fork (leaf 0xe21a433829) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x10114b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x14227c4d897) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e635469893)) (.fork (leaf 0xfa1ec3585b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1f63cc59873)) (.fork (leaf 0x1622bc54831) (leaf 0x136e6627e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(prev h 41 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 58 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 49 3 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(prev h 44 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x13e675282)) (leaf 0x1e62dc59893)) (.fork (leaf 0xba16c2681d) (leaf 0x1f23dc798e7))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021fc3783f) (leaf 0x124818)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x152874)) (leaf 0x1ae31c61847)) (.fork (leaf 0xe21b435865) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1ee39c53867)) (.fork (leaf 0x15629451883) (leaf 0x133836))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x149862)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1ca1a432845) (leaf 0x6604c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ba3546685d)) (.fork (leaf 0x16626c49883) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1a233c6384f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1161ed)) (.fork (leaf 0x1d62bc5582b) (leaf 0x124e42274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x14968b514)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xce19431823) (leaf 0x1fe3ec758db))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ba36c6989b)) (.fork (leaf 0x15a2444688b) (leaf 0xe3dc037e)))) (.fork (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x2b7)) (leaf 0x1d633c6584b)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1f63bc758e3)) (.fork (leaf 0x16e2bc53827) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x14d86a)) (leaf 0x2023045e8b9)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1e6394718c3)) (.fork (leaf 0x17627c4d893) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ae354698c3)) (.fork (leaf 0x106a0b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1f63dc79873)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x133e6027c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 40 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(pinD h 48 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(filled h 37 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(prev h 43 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(start h 3 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x144681286)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xc217c2b84f) (leaf 0x1ee35c5b877))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x18624c41803) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1558fa)) (leaf 0x1d234464889)) (.fork (leaf 0xe21bc35867) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1e23a473869)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x110e1a268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x14b8e6)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x15222414809))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e2344678cd)) (.fork (leaf 0xf21dc33857) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1de39c678af)) (.fork (leaf 0x15a2944682d) (leaf 0x12c651278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x15069928c)) (leaf 0x1722d454839)) (.fork (leaf 0xea1a432863) (leaf 0x2023fc7b8ef))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f636c4d85b)) (.fork (leaf 0x19e2bc4780f) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ba3346284d)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1762bc568ab) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x16f6d729e)) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d21a432829) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1e636c69853)) (.fork (leaf 0xf61cc3585b) (leaf 0x122814))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x140850)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 42 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(inc h 45 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 54 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x13ae6e4da)) (leaf 0x1762d459893)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1ea3cc728d5))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1f61ec3583b) (leaf 0xd259d338)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x172ede2a0)) (leaf 0x1151c5)) (.fork (leaf 0x1d61bc35863) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1d239c638a7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1328b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x15369f28e)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1ca1d432863) (leaf 0x2023c460881))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x16224446889) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1e61d439833) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1d62ec568ab) (leaf 0x11fe38270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x145e84506)) (leaf 0x1ee2e45b897)) (.fork (leaf 0x1021842f851) (leaf 0x2023e4748d9))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19226444809) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1568fc)) (leaf 0x1b6334658c3)) (.fork (leaf 0xfe1bc35867) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1e23a4728a9)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13583a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1626bd296)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xde19c31847) (leaf 0x420740c815))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x202384688a1)) (.fork (leaf 0x1422644b889) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1c234467891)) (.fork (leaf 0xee1cc33857) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x2023c4768d1)) (.fork (leaf 0x15e2ac5388f) (leaf 0x12f65727a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 39 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(inc h 55 5 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 46 5 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(prev h 42 6 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(inc h 50 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x140e7a284)) (leaf 0x17a2e45a895)) (.fork (leaf 0xba1542681d) (leaf 0x1fe3dc798d7))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee3646b857)) (.fork (leaf 0x2022043f841) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1538f6)) (leaf 0x1111c7)) (.fork (leaf 0xda1ac2682d) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1c62cc51883) (leaf 0x10d613424))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x15b6af292)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xea19422825) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1c237c6d89f)) (.fork (leaf 0x16a25449815) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x19e31c4784f)) (.fork (leaf 0xfa1d439865) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x1e23bc738af)) (.fork (leaf 0x1622b45288d) (leaf 0x13b846)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x14c69128a)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xe619431823) (leaf 0x1f63cc6d87b))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x10f18d) (leaf 0xe65c5388)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ba344668c5)) (.fork (leaf 0x10716f) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1722a453889) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1696cb29a)) (leaf 0x1c631c61883)) (.fork (leaf 0xd219c32829) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b62ec4d893) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1b635469853)) (.fork (leaf 0xfa1ec3985b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1822c4578a9) (leaf 0x13f84e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 41 3 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(pinD h 58 1 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 48 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(inc h 44 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 52 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x13de74282)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xba16c2a81d) (leaf 0x1ea3946a8b5))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021fc3d85f) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1776e72a2)) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d61ac2582b) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1c22844f821) (leaf 0x10ae0e264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1576a7290)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1ca1d434865) (leaf 0x5b036))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ba36c6685d)) (.fork (leaf 0x13625c49883) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1be344678c7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1d62bc5588b) (leaf 0x13a844)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x148e8a512)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xe619c32863) (leaf 0x1fe3ec798db))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1be3746d8d3)) (.fork (leaf 0x15626c45883) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x2b3)) (leaf 0x1b633c6588b)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1f63b47586b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x165ec4298)) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1d6394718a3)) (.fork (leaf 0x1b22e44c889) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1e234466891)) (.fork (leaf 0x1ee1dc33857) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x13365f27c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 40 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 56 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 47 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(prev h 43 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(start h 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 51 7 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x142e7e4fa)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xc217c2d857) (leaf 0x1ee39c6b8b7))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x18622c41803) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x181efc2a8)) (leaf 0x1d232462889)) (.fork (leaf 0xfa1b42682d) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16a29451825) (leaf 0x110619268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x15eeb656a)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12222408809))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1be35c6789f)) (.fork (leaf 0x16e27c4b893) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1a233c668c9)) (.fork (leaf 0xf21dc39857) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x17a2b45288d) (leaf 0x13c8c8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x14f69752c)) (leaf 0x1822e45a839)) (.fork (leaf 0xe61ac31823) (leaf 0x2023f4768bd))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f636c6585b)) (.fork (leaf 0x19e2bc4788b) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1a23344684d)) (.fork (leaf 0xf61dc3a873) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x14f8ee)) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d21e434865) (leaf 0xda19426845))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1d239462865)) (.fork (leaf 0x1be27c4d897) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1ec3583b) (leaf 0xced96242))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1622b454831) (leaf 0x13866927e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 41 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 59 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 82 [81, 90, 18] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(prev h 49 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(prev h 45 4 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x13be704de)) (leaf 0x16a2cc51833)) (.fork (leaf 0xc21742d84d) (leaf 0x1ea3cc5a875))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ea3746a855)) (.fork (leaf 0x1021f43d875) (leaf 0xd45a1246)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1518f2)) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d61ec35863) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1ce38c63867)) (.fork (leaf 0x1822844f891) (leaf 0x109e0c264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1488e0)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xda1a432845) (leaf 0x87))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1a22c448889) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1e61ec39853) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1d62bc558a3) (leaf 0x121e3c272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1448d8)) (leaf 0x16e29c4b837)) (.fork (leaf 0x1021842c821) (leaf 0x1fa3ec798bb))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1b235464859)) (.fork (leaf 0x15623445883) (leaf 0x12789e)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1578fe)) (leaf 0x1d63346588b)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1646c1580)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1ce1bc33847) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ce394718c3)) (.fork (leaf 0x1722644a889) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1a233c48851)) (.fork (leaf 0x1ee1dc39837) (leaf 0x11f80e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x13165b27a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 39 7 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(pinD h 47 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 51 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x141e7c4f6)) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0xfa1742681d) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ae34c4b857)) (.fork (leaf 0x2022043c841) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x154878)) (leaf 0x1b232463889)) (.fork (leaf 0xfa1b43284d) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x10e615428))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x15deb4294)) (leaf 0x10e1bd)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x109147) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16e2644b893) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf21d432855) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x1de3ac738af)) (.fork (leaf 0x1da2f4588ad) (leaf 0x12964b276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x14d693524)) (leaf 0x1722dc54839)) (.fork (leaf 0xe619c31843) (leaf 0x10ea1b))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1b634c6585b)) (.fork (leaf 0x19e27c4888f) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba3446688d)) (.fork (leaf 0x1021c437851) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1d22a452889) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109121) (leaf 0x16b6cf29c)) (leaf 0x19a324628c3)) (.fork (leaf 0x1d21a433849) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0xba13425845) (leaf 0x1e63ac71863)) (.fork (leaf 0x1be2844f897) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x121892))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1e638c69873)) (.fork (leaf 0x1822c457831) (leaf 0x13766727e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 41 5 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 49 5 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(prev h 44 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 15 0 4 (by decide)),(inc h 53 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x13f677282)) (leaf 0x1e62ec59893)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1f23dc798b7))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x179eec2a4)) (leaf 0x1ce33c63847)) (.fork (leaf 0xfa1b435865) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1c629451883) (leaf 0x10c611266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1596ab292)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xea1b432845) (leaf 0x73066))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x10e1dd)) (.fork (leaf 0x1a62cc49883) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1de3446788f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1d62ec5588b) (leaf 0x125643484)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x149e8c516)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xe61ac32863) (leaf 0x1f63cc758db))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f63746d8cb)) (.fork (leaf 0x19a2b44688b) (leaf 0x128820)))) (.fork (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x2bb)) (leaf 0x1d636c6588b)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1de3ac7186b)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x1368bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1686c929a)) (leaf 0x2023045e8a1)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x17627c4d88b) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ae35469893)) (.fork (leaf 0x1021e43b839) (leaf 0x120810))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1822c4578ad) (leaf 0x13466127c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 40 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 57 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 48 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(filled h 50 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(prev h 43 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(start h 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 52 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x144e82502)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xfe17c2d857) (leaf 0x1101f7))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1b235c6a899)) (.fork (leaf 0x13224444809) (leaf 0xdedb624c)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x184f02602)) (leaf 0x19e334658c3)) (.fork (leaf 0xe21bc3582f) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x11161b268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x160eba572)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xde1a433847) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0xb214424809) (leaf 0x116a2b)) (.fork (leaf 0x16e27c4b817) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1a233c66851)) (.fork (leaf 0xf21dc2b837) (leaf 0x11e80c))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1de39c5786f)) (.fork (leaf 0x1da2f45688d) (leaf 0x12d653278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x14785e)) (leaf 0x1722d44c839)) (.fork (leaf 0xd219431825) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x14224447889) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1da3346284d)) (.fork (leaf 0x1e61ec3a873) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1d62bc568ab) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1706d929e)) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d61b435863) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1d239c718a7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1b235469855)) (.fork (leaf 0xf61cc2d83b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16e2d459893) (leaf 0x139e6c280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(prev h 42 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(bitC h 58 1 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 60 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 50 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 54 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x13ae6e280)) (leaf 0x1762d4598a3)) (.fork (leaf 0xf616c2581b) (leaf 0x1fa3d4798b5))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1ea35469855)) (.fork (leaf 0xf61ac2d83b) (leaf 0xd1d9c336)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1726dd2a0)) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0x1d61b43582b) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ee3a473867)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x132834))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x152e9e28e)) (leaf 0x17a2ec5583b)) (.fork (leaf 0xea19431825) (leaf 0x2023e478881))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x14224446889) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1da3344684d)) (.fork (leaf 0xea1cc29833) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1762b45588b) (leaf 0x11f637270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x145e84286)) (leaf 0x1722dc53837)) (.fork (leaf 0x1021842f859) (leaf 0x2023e47b8b9))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1b235c4c859)) (.fork (leaf 0x15226444809) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x15687c)) (leaf 0x19e3346588b)) (.fork (leaf 0xe21bc2782f) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1d239c54869)) (.fork (leaf 0x1171a5) (leaf 0x111e1c436))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x161ebc576)) (leaf 0x17e2ec5789f)) (.fork (leaf 0xee1bc33863) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023846c8d1)) (.fork (leaf 0x13225c4a889) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1dc39837) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x2023c4778d1)) (.fork (leaf 0x1da2b44682d) (leaf 0x13d8ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 39 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 55 4 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 46 4 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 42 6 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(prev h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(prev h 50 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1428d4)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0xfa1742a84d) (leaf 0x1fe3dc798e7))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee3646b897)) (.fork (leaf 0x2022043f861) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x153876)) (leaf 0x1101c7)) (.fork (leaf 0xfa1b43584d) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1662ac51883) (leaf 0x10d613266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x15aeae292)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xda19422825) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1aa2d44a893) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1be33c6384f)) (.fork (leaf 0xf21d439855) (leaf 0xba56d236))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17a2b45582d) (leaf 0x126e46274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x14be9051e)) (leaf 0x1722dc5a899)) (.fork (leaf 0xe619431843) (leaf 0x1f63cc6d8bb))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f63746d85b)) (.fork (leaf 0x10e18d) (leaf 0xe65c5250)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x63e)) (leaf 0x1ba3346584d)) (.fork (leaf 0x10416f) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1622a453889) (leaf 0x11762744c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x168eca592)) (leaf 0x1a631c61883)) (.fork (leaf 0xd219c32849) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1d639c71863)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1b635469893)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xca58d240))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x1f63cc71873)) (.fork (leaf 0x1622bc56831) (leaf 0x134e624c2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(pinD h 58 0 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 48 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(prev h 44 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(finish h)⟩,(up h 102 [101, 110, 38] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(prev h 52 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x13d673282)) (leaf 0x1762dc59893)) (.fork (leaf 0xfa1742d855) (leaf 0x1fa3d46a8b5))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021fc3d86f) (leaf 0xd5da4246)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x176ee65ca)) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d61ec3584b) (leaf 0x20238440861))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1822844f821) (leaf 0x10a60d418))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x156ea6290)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xea1a432825) (leaf 0x5a034))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x16625449883) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1a233c6588f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xb6565234))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1da394668ad)) (.fork (leaf 0x1762bc5582b) (leaf 0x12363f272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x148e8a288)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xd619c32863) (leaf 0x1fe3ec798eb))) (.fork (.fork (leaf 0x10813f) (leaf 0x1b23544c859)) (.fork (leaf 0x19623c45883) (leaf 0xe2dbe37a)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x18ff1862e)) (leaf 0x1d636c678cb)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1656c3584)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x15a29416825))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1d6394718c3)) (.fork (leaf 0x1b22844c889) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1c234466891)) (.fork (leaf 0xee19c2b837) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x132e5e27c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 40 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(prev h 56 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 47 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(filled h 25 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 43 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 63 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 51 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x142e7e284)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0x10215d) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ae31c4b857)) (.fork (leaf 0x14622c41803) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1816fb2a8)) (leaf 0x1b232462889)) (.fork (leaf 0x1da1b43284d) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1d239c72869)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x10fe18268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x15eeb6294)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x390360680ca18822024) (leaf 0x18620c21803))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf21dc39867) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1de3ac678af)) (.fork (leaf 0x1da2c45682d) (leaf 0x13c848)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x14ee9628c)) (leaf 0x1822e45a899)) (.fork (leaf 0xe61ac31843) (leaf 0x2023f4768dd))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1b634c4d85b)) (.fork (leaf 0x19e27c4788b) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1da3446684d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1d22e454889) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x16ced229c)) (leaf 0x1aa334628c3)) (.fork (leaf 0xf21a432849) (leaf 0x20230440841))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ea3a472865)) (.fork (leaf 0x17e27c4d897) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1ec3585b) (leaf 0xce595242))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1e22c457831) (leaf 0x137e684ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 41 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(bitC h 45 0 0 (by decide)),(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 59 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(inc h 49 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 45 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 53 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x13be70280)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ea3cc6a875))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ba35462895)) (.fork (leaf 0x104a07) (leaf 0x123896)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x151872)) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d61bc3582b) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1ee39c71867)) (.fork (leaf 0x14227c4c821) (leaf 0x10960b414))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x148860)) (leaf 0x1762cc4d83b)) (.fork (leaf 0xea1b434865) (leaf 0x7))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1a228448889) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1e61ec39863) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1762bc558a3) (leaf 0x12163b272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x144858)) (leaf 0x1ee2dc53897)) (.fork (leaf 0x1021842c851) (leaf 0x1fa3ec798db))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23646a8c9)) (.fork (leaf 0x13623445883) (leaf 0x12781e)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x15787e)) (leaf 0x1b63346588b)) (.fork (leaf 0x1de1bc35867) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1d239454869)) (.fork (leaf 0x16e2bc548a7) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x14c8e8)) (leaf 0x17e2dc5789f)) (.fork (leaf 0xee1bc33827) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1e639c728e3)) (.fork (leaf 0x1422644a889) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1e234467851)) (.fork (leaf 0xee1cc2b837) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x2023c4688b1)) (.fork (leaf 0x1de2bc4782f) (leaf 0x130e5a27a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 39 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(pinD h 47 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(pinD h 43 0 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x141e7c284)) (leaf 0x1ea2e45a895)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1ee3cc738b7))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee35c69857)) (.fork (leaf 0x2022043c861) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x17e6f52a6)) (leaf 0x1a232463889)) (.fork (leaf 0xe21b42682d) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x10e615266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x15d6b3564)) (leaf 0x3783f0600bd1742b04e03c)) (.fork (leaf 0x1ca19422825) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x13e2644b893) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ea1d439865) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x1de3ac738cf)) (.fork (leaf 0x17a2c45688d) (leaf 0x128e4a276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x14d69328a)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xd619c31823) (leaf 0x1f636c5d87b))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f637c6d85b)) (.fork (leaf 0x15e27c4888f) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1da374688cd)) (.fork (leaf 0x10c16f) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1722a452889) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x14e8ec)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xf21a433829) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x10314b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x17e2844f89b) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1ec3583b) (leaf 0x121812))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x1e638c698b3)) (.fork (leaf 0x1822c457891) (leaf 0x136e664ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 41 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 58 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(prev h 49 4 (by decide))⟩,(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 44 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(pinD h 53 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x13ee76282)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xfa1742d81d) (leaf 0x1f23dc798d7))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021fc2f83f) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1528f4)) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe21b43584d) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1ce31c53867)) (.fork (leaf 0x16629451883) (leaf 0x1338b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1498e2)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ca1a432825) (leaf 0x6a054))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x1a626c49883) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1be3446788f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1181ed)) (.fork (leaf 0x1d62ec558a3) (leaf 0x125643274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x149e8c288)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1c619c32863) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ba36c6985b)) (.fork (leaf 0x19a2444688b) (leaf 0xe45c124e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x2b9)) (leaf 0x1d636c658c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13683c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x167ec829a)) (leaf 0x2023045e8b1)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b627c4d893) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021e43b869) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1622bc568a9) (leaf 0x133e604be)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 40 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(pinD h 48 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 43 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(start h 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 52 4 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x144e82286)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xbe16c2b84f) (leaf 0x3ec3f87c0f71cc3585b076))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x18628c41803) (leaf 0x12689c)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x184f022aa)) (leaf 0x1d236464889)) (.fork (leaf 0xe21bc3584f) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x110e1a432))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1606b9296)) (leaf 0x1822fc5789f)) (.fork (leaf 0xee1bc34867) (leaf 0x19222424809))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1a233c66891)) (.fork (leaf 0xf21dc33837) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1de39c6786f)) (.fork (leaf 0x1da2b45282d) (leaf 0x12ce52278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x150e9a28c)) (leaf 0x1f22e45a899)) (.fork (leaf 0xd219431845) (leaf 0x2023fc7b8df))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x12223c46889) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1da3346288d)) (.fork (leaf 0xf61d439863) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x15e2b45588b) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x16fed829e)) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d61bc3686b) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1d239c718c7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1b235469895)) (.fork (leaf 0xf61cc3583b) (leaf 0x122894))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1408d0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 42 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 60 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(inc h 50 3 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(inc h 45 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 54 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x13b66f280)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1b616c2581b) (leaf 0x1ea3cc728b5))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ba3646a895)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xd2d9e33a)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1736df2a0)) (leaf 0x19e324638c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1822844f899) (leaf 0x108e0a264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x153ea028e)) (leaf 0x1f62f45d83b)) (.fork (leaf 0xca18c22825) (leaf 0x5))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a224446889) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1e61ec3b873) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1762b45582b) (leaf 0x139842)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x146685286)) (leaf 0x1ee2e45b837)) (.fork (leaf 0x1021842e859) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1c23646a899)) (.fork (leaf 0x1922a444809) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1887092ac)) (leaf 0x1d6334658c3)) (.fork (leaf 0xde1ac3384f) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1f23a4728a9)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1358ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1626bd578)) (leaf 0x17e2ec5783f)) (.fork (leaf 0xde19c31827) (leaf 0xba1540e815))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1722644b889) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1c234467851)) (.fork (leaf 0xee1cc33837) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x2023c4768b1)) (.fork (leaf 0x15e2ac4782f) (leaf 0x12fe5827a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 39 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 55 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(inc h 46 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(inc h 42 7 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 61 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(prev h 50 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x14167b284)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1fe3dc798b7))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1b235c4b857)) (.fork (leaf 0x2022043e879) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x17d6f32a6)) (leaf 0x1151c7)) (.fork (leaf 0xe21b43284d) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x10de14266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x14a8e4)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ca1d432845) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1c237c6789f)) (.fork (leaf 0x1aa2d44c895) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1d439855) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x1e23bc678af)) (.fork (leaf 0x1da2c4568a5) (leaf 0x13b8c6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x14ce9228a)) (leaf 0x1722dc5a839)) (.fork (leaf 0xe61ac33863) (leaf 0x1f63ac6d8bb))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x11518d) (leaf 0xe6dc638a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1da344668c5)) (.fork (leaf 0x108a0f) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1d638c6586b)) (.fork (leaf 0x1d22a453889) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1696cb594)) (leaf 0x1a632c61883)) (.fork (leaf 0x1d21a433865) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x2943283505a09c1302580a) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1ec3983b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x1f63cc69873)) (.fork (leaf 0x1e22c4578a9) (leaf 0x13666527e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 41 4 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 58 5 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(inc h 44 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(prev h 52 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 45, 53, 5, 101] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x13de744e6)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xfa1742d84d) (leaf 0x1ea3545a875))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021fc3b86f) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1776e75cc)) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ee39c63867)) (.fork (leaf 0x14e29451883) (leaf 0x10ae0e41a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x157ea8290)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xd219422825) (leaf 0x5d03a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1a625c49883) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1a233c6388f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11b806))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x15e2ac4582b) (leaf 0x13a8c4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x14968b288)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xce19431843) (leaf 0x1fe3ec798bb))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1f637c6e8db)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x2b5)) (leaf 0x1d633c6588b)) (.fork (leaf 0xde19c2782f) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x165ec4586)) (leaf 0x118a2f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xde19c17827))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1d639471863)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xc758730c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1ea3cc69873)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x13365f4bc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 40 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(prev h 56 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 47 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(filled h 28 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 85 [87, 69, 21] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 43 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(start h 2 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 51 7 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1438d6)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xc217c2d84f) (leaf 0x1ee39c5b877))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x14624c41803) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x15587a)) (leaf 0x1b234464889)) (.fork (leaf 0x1da1b42682d) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x16a2b4548a5) (leaf 0x110619430))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x14b866)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1322240c809))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x1c2344678cd)) (.fork (leaf 0xf21dc39837) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1da2b45288d) (leaf 0x12be50278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x14fe9828c)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xda1a432863) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1da374668c5)) (.fork (leaf 0xee1d439833) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15e2b4558a3) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x16eed629e)) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d21a432849) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1be27c4b88f) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e636c69893)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xcf597242))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1622b448831) (leaf 0x1386694d0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(inc h 45 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(inc h 54 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x141852)) (leaf 0x1e62d459893)) (.fork (leaf 0xc21742d81d) (leaf 0x1f23d46a8b5))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1ea3544a855)) (.fork (leaf 0x1021f43a85d) (leaf 0xd4da2246)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1766e55c8)) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1d61ac3184b) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1ce38c53867)) (.fork (leaf 0x1c22844f891) (leaf 0x109e0c416))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x155ea4290)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ca1b434865) (leaf 0x4e01c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x340580a012223846010) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1e61cc31833) (leaf 0xb5563234))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1762bc5588b) (leaf 0x12263d272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x147e88288)) (leaf 0x1ee2dc53837)) (.fork (leaf 0x10218428821) (leaf 0x1fa3ec758db))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1f23646a899)) (.fork (leaf 0x13623c45883) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x18bf102ae)) (leaf 0x1b633c658c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x164ec2298)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1ce1bc33827) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ce394718a3)) (.fork (leaf 0x1b22644a889) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1dc33857) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x13e84c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 56 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(inc h 47 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 43 3 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 62 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 51 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x14267d284)) (leaf 0x1ea2f45a895)) (.fork (leaf 0x1ba1f42e81d) (leaf 0x1fe3dc738d7))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee37c6b857)) (.fork (leaf 0x20220438861) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1548f8)) (leaf 0x1d232463889)) (.fork (leaf 0xfa1b43282d) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1d239c728c9)) (.fork (leaf 0x16a2b4528a3) (leaf 0x134838))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x15e6b5294)) (leaf 0x1161bd)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x16e27c4c897) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfa1d432855) (leaf 0x11d80a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x17a2c45682d) (leaf 0x129e4c276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x14685c)) (leaf 0x1722dc4c839)) (.fork (leaf 0xe619c31823) (leaf 0x110a1f))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1f636c6989b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ba3446684d)) (.fork (leaf 0x1021c437831) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1d632c5586b)) (.fork (leaf 0x1722c454889) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x16bed029c)) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d21a433829) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1da39471865)) (.fork (leaf 0x17e2844f88f) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1b635c69893)) (.fork (leaf 0xfe1ec3985b) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x1e634c59873)) (.fork (leaf 0x1e22c457891) (leaf 0x1376674cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 41 6 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨(up h 46 [62, 14, 110] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 49 6 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(inc h 53 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x13f6774ec)) (leaf 0x1722d459895)) (.fork (leaf 0xc21742a81d) (leaf 0x1f23dc738b7))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x2022043f87d) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x17a6ed2a4)) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xda1ac3284d) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16629c51883) (leaf 0x10ce12266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x159eac556)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xea1b432825) (leaf 0x79072))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1121dd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x19e32c6388f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xb956b236))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1d62ec5582b) (leaf 0x125e44274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x14585a)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xd619431843) (leaf 0x1f63cc758bb))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1ba36c6585b)) (.fork (leaf 0x19a2b44888d) (leaf 0x1288a0)))) (.fork (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2bd)) (leaf 0x1d636c6584b)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1161a7) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1686c9590)) (leaf 0x18e31461883)) (.fork (leaf 0xe21a433865) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1d639c718c3)) (.fork (leaf 0x1b627c4d88b) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021e43a859) (leaf 0x120890))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1622bc56891) (leaf 0x1346614c0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 40 7 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 57 6 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(prev h 48 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(bitC h 45 1 2 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(start h 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(prev h 52 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x145683286)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xfe17c2b84f) (leaf 0x112a23))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1b235c6a859)) (.fork (leaf 0x15224444809) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1857032aa)) (leaf 0x1b633c668cb)) (.fork (leaf 0xe21bc3384f) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1f23a473869)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x11161b434))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1616bb296)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1ce1bc34867) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023846f8d1)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1c2344678c9)) (.fork (leaf 0xfe1dc39867) (leaf 0x11e88c))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1fe3bc678af)) (.fork (leaf 0x17a2b44682d) (leaf 0x12de54278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1478de)) (leaf 0x1f22e45a839)) (.fork (leaf 0xda19431845) (leaf 0x2023fc78881))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x16224447889) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1da3746688d)) (.fork (leaf 0xea1cc31833) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1762b4558a3) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x150870)) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d61ec3686b) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ea354698c5)) (.fork (leaf 0x1f61ec3985b) (leaf 0xd159b244))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x13a66d280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 42 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(conC h 8 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 60 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(inc h 50 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ecc4a08b74845708ac64b43838b2e327a1c0c93d11e6261a1bfc2cb058a082203ac0750d52326a048c4af096e0244271820c866f0b5c19b437d8a92152c3e6436d84361cbc3c0872686d7086c0e487550e4d0d961158ced04490d8e1e183bf041906ce0d98ca9035a06543e741b3833206cc3e7436190e20d421acc8a5114e32aa1aac9ab1ab626ba1a8c9bb136a08421a7cc970bf607140a88220868b11542cf433d94720cf21a1ca8f151232aa1a0c37506ee082219fc1e9142e0cf651e8210866f0b3c10443358fae350c3e84331982e166a196c5cb0b250c9e2c9832586e20dbc10441e99936284c0f48a1686430d941b182088507275c141431f86660ce4106431ba2a6458a134c2691f250c561348f90862309a47c7430f84d23e32185c2691f15096e12d8ea685f3096c75242d584b63a8a168c25b1d410b0612d8e9e84c3098474c42bf84c23a5a15ec2611d290aee1308e9285730984748426584ca39ea15bc2651cf10ad61328e768567099473a42b184ca39ca157c2771c450ab613b8e20855709dc70f42a584ee3872151c2671c0109b61368df0852b09b46f7426f84de378a13ec26f1bc1098e6e9827d04c63712149c27d1b810a46646891e8517322433040879916021a03bcc8700ed011e645804685072aa453d42798fae34bc3ea427186d60822135c74d0fa9011602288cb0df509a67c380011f110996737821b1ce109867468e8f0eb1097e73e8cd31cfd097675481411d55096e74d823f1d39002e0058e4b1cb5002e141825f04ee38941398e1704e2381c1368df704d60974130826504d2096c005916122be361a005c00b1b29096e12d8da284d309a46d6426584ca36ea130c2611b95097612e8dda84d709ac6f4425f84ee09cc133826d04de38dc71c8e291c46384c70a8e0b1c0637c46f1827904c6097c6e18dc51b7e36cc0928db084f3374c13c8dce850738ec724427d84fa36bc10b8db084fb097c6d942798de2324213bce19046a386a139c26704e23812133c27304ee099c131825f1baa375c6e78dc31b8a36fc6d981231b6109de1378de484e709b46f9427184e209bc1358de684e309b46fa426f9bba000c6ef426d9bd608646f6426b84ba099c6ec425d84c209746e4426184ca09846dc426584d209946d5426984d209ac8af915d1b0909ae0058d9284d3096c6d0426784ba098c6e3425d84c209746db426184ca09846d4426584ca099c8ae915b1b05099e0058d9084cb096c6cf426384ba097c6da425d84c209746d3426184c2098c8ad91591b01098e0058d8e84c3096c6ce425f84ba369412f826122ae45546be42618016362a12fc25b1b31097612e825f22b2455c6bf425f8016363212ecd9b04b7322c6cb400b990e3622004c0091a4e002a126c0091a4a002a124c0091a46002a123c0091a42002a121c0091a26002a003c00919e6002a002c0051976001a11fc0051972001a11ac005196e001a001c005196a001a000c0011966000a10dc0011962000a10cc001195e000a10bc001195a000a108cc8d1912329a106cc8b190e3292105cc89191a328a104cc8719163282103c00b190a0022101c00b190600220ffc00b190200220fbc00b18fe00220facc71001507ce620800a83e32f2c00541ef958a002a0f6cac3001507ae49b800683d324cc00341e7925a001a0f2c92b000d078e494800683c323a400141df91ce000a0eec8e50005076e470800283b3237c00141d791ba002a0eac8db0015074e3b4800683a31d8c00341cf8ec2001a0e6c7250005072e3908002837f1c6400141bb8da6001a0d3c6d1000d06963678006833f1b2c003419d8d92001a0c8c6c7000d060e362800682fb1b0c003417b8d3a000a0b0c6990005057e34a800282bb1a34003415b8d16001a0abc689000d05363438006828f1a1400341438d06001a09dc681000d04b633f8006825719f400341298cf6001a093c64f000504963258002824719240014121800e191c002411f800e1914002411d800e190c002411b800e19040024119800e18fc0024113800e18f4002410d800618ec000410b800618e40004109800618dc0004107800618d400040ff800618cc00040fd800618c400040f9801218ac00540f78012189400540f58012188c00540f38012188400540f18012187c00540ef8c360022076c619001103ae307800881b3177c00440d58bb60022065c56f001103262b68008818f113c00440c588960022061c447001103062218008817f0b0400240bd857e001205dc2bd000902e615d8004814b0ae400240a3856e0012050c2b10009027e1578004813b09c4000409b84de000204cc26d0001025e1328000812b097c004409384ba0022048c127000902360918004810b04840024083823e0012040c11d000901f6079800080df03c4000406981420012033c09d0009019604c800480c7025c002405f8126001202ec0910009016e034800080b3019c000405780ca000202ac0630001014e02e800480a3016c002404f80ae0012026c055000901260298004807701440024035809e0012012c04d0009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xdcc19640678fd206a472f8e5d0e16162406f8c8e80bb019c02e83b280bf017c03483b28c6b29f469c8a84844f325c1fc8cdf044d18ce649883b1a6220e22cbcc9f0b3a33b42cb459b8b36327a2c9c593193d18c62ce8c9e8c5f20dc649462d906a324a315c83b19250e461c88c9a8c5300044754611848e2f32124c249188d0936126861081a7034c6474627912a325a312c891192d188e11a86d68c43286464d461f942a326a043c3dd010d187600082748c370f7464686be8c33285c64d461780061a3a30ac98f1931184e4c68c988c1f086c07d4395872a326a1ccc3991935183611f877480d7086403540cd819a323a06bc0d7191d181e0678c8e8bf3034464742ff85fe3262013c217004d17de17e8c98858700141614573848e15ca030c00300c117d610d8726860f0c1c64c4305860a3262180c301193117ce4c38c988bdb093463b45eb93163262004c00918f917a644b8c968bc720cc64945958b2a327a2f0c227192d08a61148c9686cb0d9464b45df8e0232422eec2190d3d176e37d8c908baf1bf464845d39132325a2e8c6ff1921173e4498c968b9b223c64b42b580121872155c21b101a1c9c3a8426f856a0aac7338e3b1922392c7288e3f04de389c3718e288557392c15545c985b60b8410445c39db61f8c76e45bd842e250c33a865684d71f6c13545bb866a07443ef82108b6f291c5278caa8b5f014c10645ad975a16ae5bc8d6116e1146e28d8dd085570aac72a45038a0644822d3c503223d13fe27f8dfc89eb13d470645a3993623fc54c8a128b23324c35385908b33262464c45919926218c41b458f8aa614fc654433b9ff20cec7fd458d9e5e219c798458ba09628fc82640a399320bfc05183008b131fc40d88211000a08322c3cf6d0a663daa2c2cf3d1e5e3cc467745819ff226f47fd457f949232aa181c303193115f6461888e8af71b844474579854e136a2bacc99060e32fc18144cb86a2132c10845719766117c5b8456f947628dc655456d8d52323c06b8cbf01a5158614485a9095d157e2a881350a2d153e32e89868a7b1e043c4820a8a6f31b4331453391a23242293cc9704660fe2111cc970466088c291c1c7038a08221e0c6bb0df50ef63ab87cc855b32640a1815b13090a8e3cd879d041509de2ab847484e7085c32b42678f2a1e341054265992620ec69f883684c31d3c430885484bf278c4ef820a84b70f041de8ca8816f29fc6b48a7a8017097c291825b04c209b47458265055a0a8c005826704e609dc7358e6d1c76149c7138e5d1bf202dc64745279c0238542938e291cbe382c3748c908a4f388c7088e211c6a39147258e5685470a8c7188e3b1c850ab671d82ad1c8a39640058e6c8a47097475a425f9d8e3b14291825f1d6d148e1368e87057e0be415bc25d1d6509b615b85230556396413682ad1c8d148e73482ab1c963952155c26d1c76390a137c2631c5909b613182a31c65098e15585230a4e09b4137851b04c5149e27f8dfe8a4713d4707451b9b9a19e46e740079ef2001c7bd45139f6600147da45119f82257c7e1450f992241f455d907e8a1b43a422290ea8a07327c88d85ab223114068a1824d22890abe8a5800922990ab61518e35055e13d41398e1285470ab428084ff0545140627a8e1089ff37e46498dfb00ea323a12ecea904ba325c3cf8eaa89f33e9c1548fa489ef1d5c45e885889eb38241ee8e0a89e73fcc80390091ff23fec7f68d051fc913c61088235041913be14e82db04e913b63a687d2899723e44c744c78b561672262c86310c20d4225ac001059a12d2261c9c9195513064d389b10cda127c10889c1195512f635186a5191e326c2d4841505020e4224fc9bf093d12e65cf8b8116ed12d613f8274894720e4649449f938a08421a5c94117062dda0ddc34b137a32620aec7d103a20574108419d992206740dd86fc891b1214439838e890f284464d41d18f9a07443e8448590ee21ec1a84483869a0d1c106447f91961d443e6447da09641341e28a51193509c61b3827088f72dcc6a58b7a88f3166464f447791861bea23ac2a709a111ae5698ad5041505060a08787192d073e0e781d30f9d11864518c8f006e034222fc95112ae082a22dc4e309ca0832228c0a701560822227c47508e608220c1cc910dfe060c37d444d9426326a225ca4d14a60842224ca831a762a12223c455193d11162998b8d1931110e2728103096510de098836485370a6c271842f89b6335c26a43a786ae0e9a214caa3155e32aa211c083041900a60148c8e883f251410544178faa34ac3e9441395c22b7c10544118ea20df2204cee11ded10165588a8688031abc42b43ff91e628621fdca1b19350ed622a83b487f3088c64b43f7871e26221f9d0ff048e44021f7cce904450fae49f8a82878b412c1e2904c87cf084447c8a1a87c71df45bb43dd8d7a32421edd01d20650f66845824321190eee89483ba87af119c2c9439d873a44d21ddc39d22650e5e1cb8c9a876b16a42ce41c98392324c1d6c86110b50e9e2d48596872f0e5467b8396874b1f743ea43a38fba1f8465543a1a192139c865439f936234bc4d7439da25a0924897439b8efa2df21c9c7cd1a8e1f3a1c7c9b7137232aa1c0c38119310e2e4d48d5d134d08961128c96867f0cfc64d42218442325a1c4c4d719fa13621c3cb8b0efa)) (q (ReplayFast.packedGroup 6 0x326432f85ea8e4719bc5d989ac8bd72e2c2ccc5991aae17aa390c66f176626aa38fc4df0a82136238ec8630d66215a38dcc91156a324435d86770bb51c6664b822119ba178232dc65b04e51c5e3a5886110b11c3e2f9814d0c290f9e64d833f067a1a9c1f3470d867a084447c86208abf14842af46b78d6e177229dc53b0a2d1c163cc85268e07325c118824106c9190e3a581c88b63305c2d88c9a8b47326c3538642815b326c60a85a2815302a405682088e033264292803705fd1bfe10586eb04e51bf642c88570e961abc1a846fb8e9e2162352c1bd0d491bce1548a31075d1bbe5bf8b7a8ddb227c3bc889a8c9b059c668816c850f326c14383bf073103a61a8886b0c99039e07480e719511bae3c7878b04151ba647889070c511b665d387e10fa11b5e4d389ab03ca057236ac65d04e51b4e22c8457041111c664f84708da31e445d98b7086030c0467a83048d9f326c3518c150c87326c47f8642875b1d3c1d646cd84220d4448789b08d97227c3c2889a8997132c64c46c98d5e218c363c85b1a8a215a362c8f30c791b0e56686c28d4b02bc35246c391ee18f2360c02b015a04cc01343b5854218720e1c3b5193d01f6081816a80df01f403785928383070c0e08208832f064c0cb8362826f04c409b85cc8d7f08cc11e86268d7b11bc23682088d57058c66d81648d53064c0cb820c8b3f16a42cf46a5848a08cc098822c885710ac54c8c9a8ccf0b8c17282088c9b0e3c43483508c97244c314464992ba29ea213c6491522109c64d4649952a3262146c28d12023262323d05720b20f14322d03f204240aa321cc9b151a1132320cc8f01ae331c2fc460ba04e4102304d027207517667ff90148b133f547f445119faa3fba185c30b0a21161e79a8f4a8acf3cd47a845659e123c7a2b1cf091e490ae615c8ef684bb0974769451b9d763b4a289c25d1d99143675d8ecc89f313e4326903c89f313e4325902889f30af43249016857b0a942c39000854b001c2898fea800f13e415282bd000e3e7227cc4f91fad0a9628682a50c8e3d8a286c50d0c8a3d32286c4f10c863cda278c2c10c823c82160c2c10a363c2a160c2b90a1a3be215cc2b105823b8a158c25d05723b3a12ec2b104ba3af21a6c34d138627341a384f08a071fa40d485888a032af4333444198de248a12ccc6f0d81095e12c8256811f0964047404b8882012a27fc5670ac906de2b381b68117176404544338c16158a149c609086501e6304807884c7098c72882930a023992158c263056213fc72943f387e6140a328c3f30ca1193e32786508d43431c86b469fa18a435a34ed0c721a91a6e86290d48d33429485a4697a14a42ca34ad06b06291a4e824905c8d23411c82e468fa092416a346d04720b51a2e80e90348d13407c81946879fea402a342cff720151a0e7fb900c8d030c3c7f042699eae09a233fcf5904d119f67968f408cf73cac7a046639e5a3d0a330ceff1e29195e7808f168017002c777465580163bb2131c65504c638ba32ace2b1c810abe89c82ae85f344dc15742bfa27244fa15bd137227d09b61368ed6852b09b476a400b84da002c76c426f852a3afa136c655056e0be415f826f04da3a2232ac2951d85194e14a8ec0855f44ec157439da2560e72281d1170a05194688a85028b4f44442d343f3a1ce0fca327d0e507e513d687184f48a1f438427a4315a0f60c52188d07906210f6683b83d90a1e42121ecc3d921251936812864ba02619267fe85879fce144e27c8fd2861f3e8c18742d59f420b52168cf9f05a114467cd82bc89f3001c28885131f3213e47d445138a263eda288c5111f8909a67b4826885773d9c15d42b39eca0aca185cf610549001e323830b000e3d7c2c38f6e800f001c7be46479e92191679986439e3a1906783851b9dea143676f82c19d960ae612e8eb88563398c149425d8a02097416082b91d023984158425d84ba3ab2280ce4f09ff38ac71e427d9b7e09f218dcdbd04f90abe18d82af0a024522157c2af22a10c6e18d84ff0a02451a27fc2af229d0fce1f990fd0a1a43ca1f9c3f3221113d627a90fb0a1a43c227ac3f3220d0c5618a850f21110c561ec909686230c44287908686230f6484a430f861e0c4427c8fb08623144c7df430f8a223f3216ac2d5061e13e47d7430f8a263ef216ac5111f950b4616882d509f23eb216ac5131f750b462888fc8857b0af416884f91f550b462898fb8857b14447e3426984d20af42c38f76857b001c7c242bb862a0aec2c38f748577001c7c142b386220acc2c38f728567001c7c042a5861e0a942c38f70854b001c7bf4295852a0b541378e8505790a5612e8eb085270a4c16882bb05663a0a149c25d1d5d09f615284f509fe0a5413e82930a35130e01c8c8e893f41c4837849f20de109c838449f9522326a17ecabb1921034642f886310ca2184260890f042219b44d5849f0985033e64c8c8f006e034406782fd198a120a193cc9f0b8a0c9a31fcc9f0b960c9a2bfd04b209a11f42bf463d8002253c48a88ea8b3b325c09f852689db1f6c2764579992e230c2bd44ef8b8a15e210dc00109dd03ee10d8459020203ea25ec37509790e9e64f83570b520e9c676859c8c770e9c64f4275800209fc22b82748c73086c0a2811501f507260de81c88c6f2e045ce8b76849f14cc1274373993e) (q (ReplayFast.packedGroup 6 0x20f664b8603015e20f229dc5190a750cb664f81bd065921b61a980af087621b244ccedb1dba06a40d8820c912f05940468166906f1d643ab84d48f4319dc2e8479f817e0832376c8c30dd9144e4a985128dab00bc09e81648d2f392c13146958ce61b52289cab10dc229ea215c23f04210ae63cf883684fb225c7648c8f04fa38ec2898409110a0ae2188c79f085622647f9868307b61a3434a86970f4242bc851831120ce415c821902f09e6406a3adc79f08562264804901b20061d6a471c79f0f411d163cf87448f3b10ac34a43d988560f62329c8970ca50c2e24f830a800f225c24f879d000e3fba168c49f05a10b5624f82d48d03127c3404295912e0a52137c89704dd09763ce889704b909b644b826c854b225c24f879d054913c644b879d09e113e63ce849f112e13e215ec79d112e127c15e901491c31e7444b851291bf225c3ce82b88563225c3ce82b084c7225c3ce82628583225c3ce82c11e49198600586608caf002c32b464f8f3e193a1f9c79f07e519463cf865089eb1e7c27a450f8f3e143a34cc8990d31237644c869691b710ac1884315885641b418a48d991324282147c89921450a36146828f1935235e104827111ab0a841d7404f82ca013c0b548d3828a0524104457d8afa325a468c8f3089921f60a88153041115c63cc857090f321f443c8210918f08cc09f81648f7324543dc46198c3e355c30c48c59ff20d347fd43d18cee2ee44d343c987920f44654407580ea324a460c2cd05a6082245dcc970272149a40fcc9b20460f1440f48b591ee2bda459cc97029622b612282288cb319a432c827291530cec7f68fcf1fb11a863cf90c3106a1a84328850f114b0e742d383bb1129228e4298d4f10a117fe2fe85ff0b9920064008c928cab25045bb400b912e1954005881b1d91002e14a800a91334264238909a912f39f40828e7e8f3f2ecc87a479d84fa323a24fc79d0f3e326a215cc8f093e10ac64c4895a2820aba386c70d1935177636d86b50bb9219e64b81490466219c3d34893827e22462a38516911f2ac4425488d8dbe19c436a488b991e02ac119802b0c0d22162e18eb690ff0a9c2a384d090f71d2c3f487d490ef04f4096437b99361a9c529848686f30dec1bc8606807f00fc014802690eb327c2e281c28ab32d2c5a48210872f15642a48b7480fb064c03e4287886a102a02fc397050e083202ec05d00be035a1d9c3dd0d760eca439c20b04ce21c636f867104e521be476890b0c510aae105873304ce324c105846b055521b620a840a90d70a9c21d83b890d31b6c36f820a8f0f326c3c38c9890cf04b401581750c991ae63c987570d72099a42fc20b08261d541b647b599322a343da484f9766269a096c02b004d049609681570bad048e09281230bb5177e2ef812b0bb5212e5d9867704ce1b5a01ec029007a009a424c5490a2d211e0c6818709b11dfe21d8bb30efd211664988610e76128a1cdcb8b0735210e140883e90832ecc33b89a6907f0a7c30e4709805e009a035c07f00d51c1e384870719551dce0be8772907b325c119813f044909e63ed874b04f11e1664c83510f091d6e80c903120861d6a3c1c7830c2920ee2a589aa8ecb146465441a7992e09143b241918322069c2eb48398fb6084241bd0c30d421d1441ad0d10741067e477862882fb067c0be85d6906742fc8674831821e13941c4482f9e5e21b4798482d8f4e04c4415c1770c9920a664988630d4e2072411cc93114a217c319482186da082a40fd02b207e414a40ecc930c5a34f4317440186a2131420042639c76098a18dc49b09b109f618d803904f91fd67ec8fec87873b6c3fa8edc81a704c440c404d81a601343034397993601cc1e1839690373b6c0cd8edc87ab412c1ea904c9033083435488178062193240ac743096d203e4dd8722901b1d64405c4d519f61362404d0ad217d1e2e1de87570f15201e76d87f11db91ffe7828f0c8fe700ac32645eb937617aa394c53d0e51135e67e84d68fc73cbc4378f308eeb326c1a882110eea26c2225d04b089641323e5cc930e6e229425141a587f6069422647c5854213423dcc8f30c5116e62dc84e109a91ed6146870e8f6326ac6ac89ac8f5b19b44d547a7992e08cc09882248f473b6c3f48edc8f4342e41d0869b218243443a2479f9f2a0a3c7cb442ba0de10ac838479d9f2a0a347cb474389c21d0a3cbc8ff15ed08c611b823119511ca639485f48f271d5c5d683bd0f1704b43ea475b8d26191c34a90670d2e0c443ad476990be1da20eac1d509451e1e47c861503d60fea3c2c211099623e43c1cd290c251dfe17e89ab0eef19dc648477591f2079c1fd4773833a186237dc8610df507d6351820a83af075c0fa8caa8ee301d4303476f8e560daa06fce5f1cba037c072820c8ae70a8421741a3834615ca3b6c46b06951dae10b85228ed32194655406da086415a035c06d00d51d9e82b906682bb046c089813b02b91d960a582208d83010c3604763828604a42eb476186a208443afc90d13611ae635c88508ebb2eb41de475b8d36428c3a28753a15e4304868474992362eac4d847458c9e143c1ce85a7056e0eec17c474389be32a23a0c13b02b6175a39fc1bd0e2e34d4321473590c60842398c24b19511cb616f82d90a451c9e3bb877b04151c967868f228e471c846ac87228bd7) (ReplayFast.packedGroup 6 0x295621190c092ab253c4aa820a94a3327c2e5863a949f0d0c1fd43e397160f8a523c7910b5929163be8a1a9487161c1854a41820605a251fc98916e128e634b8a339c4e1b8c71449e79e1e3c8c4f34a2f951a28b612f8634945724ec7f84a29930a24224a6c947129a082a23ccd1908f1288e64d84871ad2187a50fcc9b151a0fea3bdc94b0ef5287635d8a3494372de46b38b7694330d341cf48ed8d7a0a9c47646398d7a18e2024c049004a0c0a215c3cf149a10aa241cff909063fea50bd00709e63fe47fd89e91fb2270c43c8a1585663ce47a74a139ff2284643b8ffa941f225c0674a0d875e341c1d84a0986460c64181467d8a2219f2503c7e90f9d045e08b80fa8567127c159430b893e0c2a15dc49f057519fe24f867e84d3127c13442a5893e0a9215ec49f0579280e2d48455096d10ae215820c9077151c41d49ff97562dea041c51f0a2d0206041808102d5021615384ef010a13424fecab10dad06c601881b1035d069e64b85fb034d27e646587570d5e228a4fbcc8f0062190248ecbb31239018e1dc8063075d1d4e1aa866f0d991a267ec8ff309e61a0c80d8689205e1a34821879d20ae1a6c4c287530e8927d601b88c693e70434084867712f51cce56a873293e32ac43708a8d14fd225681590450d261e7434d864f073a22541dd85a70a1e43448608423130a415c323858b206d1ffe79e82290b1a1ffa4f7cc93098a18ca474c22507de23a24b6c3d50896000c22d465f99320d44265865f096922ce337896c834f325c4598ccb034d27b645e881104161d4442d47f79db61fdc76e49eb8cee230c0e849e99ff227347fd49e79e763c0c2b2471b8e36232c64849e192aa19d44d349dd951a24fc22449db897e42e24eac8690416252c54149d3820a12ba386c11b023e1c324e3ca8d138d274633787df0fa1273e2138a8d0e01272e04284da939319c434c49c795520faa4e2c7590be926f65bf8ba116f926be39b88610fb61832391c15d0e452406216890093531d542fa428392a60a0a4d2c86510a9127e7ae823d1eb509b624f826d13463b42136c26d1dd1268e76d8edd19ce3b221add011201e0d6c4f28c9a93431c2c388821082db00ec012816c933f102c20d840f195126766b38a80933706640ca8ca88f832dec6a48b708f7709dc2ab82a71a2a134a2f1c7bb0f82178a4cad057130a108a4c9ceb70a363b94773881b1d9214324c8cc97015e08cc1f7cc9707de08924c7cc3100112636479825f0c5125ee13387cc92f319dc34c48578a66091442b496fa0a641542c590370c1123765d688130efa1f6234cc8cb077919f6801833b11cd198e33e86631e5e3cc47938cef1e310c563008c9e81d31b241aa835101d21d3c42c8b09160e0e2a147c315051d0b4618a88dc85670acc1684295852a3ba224fc26d1dd50a3e1478698861f0a3c85842d585aa127c1878fe2927b0b547ef493b85aa3f7246dd06911b502ce059896e8fd70f1464d844b0fde1fac2bf423d847a323a446c46b12f5210e00a89788f73042c49d473f90021cfa35bc9d70d461ada1aec2d906ba210a3bdc77b1119135e49e87b8830f061c0c684d7108d1c163c887048de7175437946a58bfa1a92362c9df0d89217e086885e90ef270c24189cd085508861108c968c33186464d4599815621da25ac59919310d9e22b8367054212d205ec0a1017a134a180c30119311b0e4ef86c280ef01d403b451b8ca6146a4c5c533117e0d921a9c35310d526264ae895b04150aae1558c92889f113c30e498791fe3262058ca83089208940588c8e930b419c46d49818cee1f324bfc043004d14d629a824c92f7082c13387510ff61cca4bcc6bd107d25de29484df096d25c645e86d692df02d410447338e6617d2425c8411226212a4b6c7df0fa517b660985ec8faf055c09587d692d7217c105496788c61194104485f821203fc3fd885e92cb11ac23d479d8f3a23724b1c03901ad25867e88fd883770d240dd8ca891b30ac446f840910363b2241cd05307b3236483283d890271f7c41c48119026204410549598042007c06f8c8e92af254c5588a7a928722fc6484767a0861d9c46d41bb9ff206ec7fd493b88d623dc31443499ff63fe41a489398b02326249bcff91a0a3fea49ac9e506ae326a20fc94b083d24ce64f85951a1a166a498cab1125f19dc4d5492d8dce1b94209475f95521d7a300c60118d6325a495cc911562176a3cdc79b15c22dc2494c8571a8221522d8c5b11925249e2728111101524963c68bad15c22de2491c139027a082248fcbad123b099c5b840dd8e860374071845a817702ec10649199e3216347918f389213143c3a9c28f0ea5241e5588c90920b324c430881c8ecb054c00682d70b0b00b4481451d8a3a1d92114cf3f0b0a3c6479142218452332c110446988d20ed2481c20908a2009a3f1c82f0fc6084243ccf2f10f23cc20d7c23302cd06ae0d581af195124062108ca891f7415c86890672182236c211c28f215d0e562138a8d0729013e0b5804f084523d62138a7c80eb01d464748ef8a4a23ba478c003079e0832477c03702c923b608a84d087ff326c54683fe91d7245c314439b975a25241cd48e98a662162371c6e31921239e7f29003200a16047e885888a57326401b852b05fd07ae30a870f03d6084235bc6db0d6d239630380650bf1)))) (q (q (ReplayFast.packedGroup 6 0x161c43b856512b22362561cff91ff627a45614b9b84ce0f4648a83d0973307140e38c9906fe01242918b97864a0a7233ecfd10cfa32625cac001044524de11986ca8c2f325c2288526824b049430b48e7957e24dc4734b91992e02bc2934b8f9fda2d5a4a1c9430dc602bc2e64b8d8dc6087c2e64a7d951a252453e49f38ea227ca1e9d04b209a0f2e1e583d319512c867f2858116411b2e01b86ca963b2c742ae416d8e961f3a014c02902da009a5c0c18f1d912de607080dc9693102446c80671db51f3641b87cc8dab14c436a4271827a04e41388b79124529667a982ba921729843b948d5993200dc48545698b8a082419288d4861b3b9455d4303861a0bfa05acb751aea2dc2024c0ab169100be64c8bc1016a0b4c52c802f004e0c0c02480470192012c2b4855c96f323041da4b6f8272045a5b5c37f10852da631a8c9096cf140c76e4b618d460cca421c325108608225abd003157d2d4601b81ae969f08fc4d0430d861a17da47ac90b11ea0bfa5a6c319064615d25a4cc99059629625a1caf319212d0601c80370be51776213830486671ff42ee41aba096413456d83d3079606aa161c33305852cfe5bb8d4d16f52cee3a78b310e762ce6430860c94233fc434183db1fa240dc7ec835b1fda412c826875b14a63fe47f8868307b63f4464c90371fb20d6c7f683d514221d6a58fd037118a23c4803868d15721e74817869b20862c7a59ac4091e1d2cce20485648857412c82683d508552cbe2c48a13093d10ae529842a965b15945214b2ba0062afc8154b298cd61f3a593cedb1dba2264592c23515b12c8e81b8f270ffe3d4c15d893b1e463ce43428ff11e9e401c1598ab91fb21a2c590cfed0eb52c7e47d85d8963b093c12b856a87e3108c88683f0963742b481f883894f73d3c15949cf841a0c7c16148a588123c3c791479f8772018c3cf475fa0861a4c323879d130a1a6c21183f1a182434428788a48793111450d4305860a326214ec29d0c3901fe1e4807f076d0c1e1f882fe860b0c1c660830486fb11145bd42bd857a32443c886e114f50af664784fb0a1215d464c85490a8e142c64b837d057a273c01b8233112e1d7c6484b1986de11a23afc953178219dc4988635069a2db446581d08a0b270c3af437d993e17142a4877d0a8e254c64784fb0a1215d464c85051782324455886771262210415488cb03a20df41a687591636139426a49c1a05a40fc4b789c120a52c5663386e115622c1a578c23902cd2b36339827289af2b7c26b462f8c5e18b411e8acc890b23fc5c18af086c312141b04b138e6e18ca588c369083202bc20544499552254c22445958b6212bc2ca810106812c1e5468949150d173e6098c0f195515f6461857d1aa2173a582cd3107cd2bce05786e30e412bc639d8af695df162424f4aed91e623aa525c0af0dc6255c64841e383ce078c1fd424994960922575c67108261a8c2ee41f58ff61ff410541e990de07d40f44ae9947a1862485cc9908320bfa0cfc90b033d16ee3a885f484d709ac108866b0b752b9e63388bd1135221676488848e43254c5588a8282bb057439047338f1a1d443994ae5993e17141da8ae38a46164a442c8e11109192e47b8ad30c952b7647b864a95b70f5410683cfa0960f3c82648858812221446c48f1a09641341ea88f108952b663f487f104212b5e09581570fa11ece3d98668956f2adc1084ad18202231a567d04b07964132566c10502d52b2e33b847e8ea70d443a94ac795be1b124d6c9ad1a5a26c2562c5b1066212ec25b4ac393860842560cb6d13f9297608284b28b67327c2d085b30c61296664c802f004e0c5c18149c1878a40822d3c86310c21da44e08210828f051c3e743bb8b4e0eea519c5a10b4a32a2257c5b1182a12ba34bcaad15051a26519869686b70d6c52e8688912b297444a48e394ba0c3c47148d994b228cc46c42b994ba0ae2350ca5d0d411d6e1ad8a5d0eb50c461ad8a5d062109f65198a5904f91d1652e88e28bb329743a2449f86b61762003ca591466127c003468b86b61a2a1edc35b07b50976519825c89e328cc52c84f089f30d6c52c8a33093e13e2470ca3311c1237e5198a5911bd0ac651982b084c728cc131440994b21022160ca5914660b02330ca590cc1002e52c800b1dfe3c5a1ceca5d07390eee52e83ba957f0d6c80c4abd94b23bf255dca591df52ae61ad901a956f243c3668d2d13592abe1a887b0954719cc4d349d384ca274a550cc9f0b4216d4318448d896e12ec3184361891a0d841c74a9f8ce225ea39ac8610e69183e080860e93a718bc31985b113a51c0655a8840857b326420c870081ab327c2d0863101aa12da152ca5906b628cc15285d914be0af2452ca5d0ca22292066c03701992a7633b81830dad2a6e558895314fd19a633b8bb30fa1196e334865a953315942b3c56705652a5e1e3858e952b00dc5404a93888a2dca544ccff0bed2a0608086cb8a62059205dc8bf0ff21b2a034c06900a602ea21fc31f06010ad621f82b494f732445e085470a922ac433b8953118629aa53bc6b512a929d624984dc88f732644a4847a94d7060c4fe4a6591fe287a531c4710826134252fc9371fc9297689185d52249195e52c8efd0cad08a67948228855b3264156815b1ac2184a52ccef110023bca23ccc9f08f2164a52bc0510419) (q (ReplayFast.packedGroup 6 0x3f6c221830b163e161c3d18565045e1022266c455192e0c8c1978599173e22ec19344b79292180431a8c9084af030c64984b7191e095c5e084b7192e0c8c1978599099a324212bcc9111fe2e0c5468949191e325c1198bc116c22bcc39084cd0dbe04f43b6822517962f1c0768093019615742b58257049d13e681584cf874e4082266ca8d192e2d8457987210dbe22343b680010f32088a25bc949151a180431a8c9081d710245a48edc818703ac22a83a1214e030c7f28fd11e8e324c781868913262aec78689191e9e0acc75b826f04da195c55e8f110cc609a42c68f191e4e3cf47a982bb05aa24ec64b802f20be42e42e290d9066603ac22a8c990a62110c0618c8f192e08cc4a98bc10c02292c10c8c90866744341d39021142108664988635084e033a075cc911e0600bc64980c31fca323c10c8c9712a62f044988ab1108203ac0f286771562232c5b090d9206e417c78c858d1e8e3adc137826d157a3c447938f3d1ea60aec7e8893b1fe21a244c98abb1e1a3c8c50b8ab912323d3c1598fd91fda443422a8c150cae198c13482d50d061a2c71d89531932171464b8e4b096e07944658c971d922e043d386e30ba2056c09882a9193200dc64b8233178e2f14000888d052221c41998920896f0e9c810902f20861a4c237867d157e40ac323903f130a0a3c47183d920a641541ea83cf10ee2c9c7fc84f90967397c72e8b4f01bd11be3b98a6103050cce29b828a845f14347648b810f4d03ae64c80370466254c52580b50f3203aa10ccc99006e325c11989531782180452580b50f323244075c953193224c431a8531084e283a061cc99192e324c061822f027204f45b583250432071c1be8c8f006e029c035846f01d63242117cc911932323c64b822f066607140e3837f16d602ac197870888df32644af80b30a62110c18f857486fb18041934333992e149c19183190bba2bca117cc99191e00dc3008953192203ae64c8635084e14c418140c3978211c464780c30f32286c2228b4c818711b464b846f191e114464c80c3191e11c45e08601169a254c1be40c384460b2c1978708816725744ad888c805f325c264802f01660da42fe832c816702cc4a48a8d192e00bc0de84cf0992324431a8601065a0dc41b7892301f6185c64740b3992e00bc0de8c8f0166030c1b8836f1246045c30b40c38166325c01784c9065902ce6488601016618045df8c8e81672f044a98ab112ae1b6c36f841317362dc2024c8f9149a287a017c02f192e01242fe84bf099217146498bc119220ccc64b80490bfa0da426485c5087621ac2cb859301b21cb40e281c7076a2b940598b97081603ac061858f191e08bc0158bc501261932199c94109ae0ccc2a085550262323c057823317221e9c381898b100207140e381770d922a3455884b303d220ac519802b086a235c1ee8bdc89672e0c47f8bca866725e413386a3066500be64b80490bfa32646478037046602bc1b38531105a324464b85fd178225e433b879906ca0fe4076802f0a4501260248c90896340dc47888c520ae400c4c28abf084640ac58d82b886d719bc3e941e9896e33442584049992e324c5e08b61191e08cc52e892518b2313c6b38be3191e29744928c9316c2133425f84c9192e2f042ab8757119601240f4837106de248c54f8d67192e08cc1b58a8d11961d5c6b38b6116a61e543c6826711e621bc4c68bcb162e27e44518ad90f9e1bdc3788a8286d72f3c5bb8445096612dc08085830c2d07a654688cb1ace2d842e28c970b2e164c2d88801038a25ec1d3836b11961b2454687571ace08cc5b0879916a61e543c6826703d20004479898d08a22d045e58b1700ba140c5948bd886d72f3c34c879316ee19c422284b3020a0dac10581e917c22632024cc8f14ba325c11984c9193201241b8836f12462e62024cc99192e13242e28593038a071c1bf8b6b172e14c40244be3956203445f1813117ca2a3426b8af30e4227544c587fb0eaa216c42c86f1162e269a5f2cbc115622f8c64b8131046613242e28c99006e2f941b78bc502ee19325f2c59310021d5c4658841162e21625f1cb9b12f12a7e56f8a9f08252f8658b8bd8973314c454a804917320c9a492cc9316c22f0449289571562254c36f841317362dc252ecc9316c22f04300892512ae2ac44a986df08262e6c5b8492596c212fc2648925151a109c64c80370a620c0a492c63512ba262420987fb0e6624943c689a9088a29725efc6a714a61862226c5b10b521132575c67301d1106e29785a5083608ec1264309806e14c420c88c1061125ee3ab8adf11962d84575897a97bb0eb43a94bdb91f226d430946278c4e35342e94bd98d921bec1084bd79a6609825eacc3717a12f4e2c08b22905704c40fc882a97a3327c1b484788257055c09587ce979f2e0c5648a1a96933adc5a44bcd86460a725e5cb410c992f2600289a0978f063c1338001178b325c11083650156148a5e1cc9f037a17f423c4bbf993200dc29883031522254c5b44b97827204f45cb8922977b015c3034bbb92a602d25dbcc6715e3254c05a457b917e15ea0cac19515e12ebe18790c0974f05dc1164b1188760b1c5884aa78ed22a9c0684ba593860d1c5d1c30b164e2ccc2c34b9f838e07142918967172d12b62598d19095919f664c8eb70cfa400c1858ff91ff6) (ReplayFast.packedGroup 6 0x1fe445e85d294ef3f4464c8b5707ca3fe47fd8ba50b111cee6488a7712550d8639d836109452afe42d8d350e2d2af648c8a7a8fcf397c4d08e5c8fcb1f943f38caa957719e423f48ab8ce211aa380cad311551ac6131850c8323324455a8c97046602bc5c88719044e1e64299895302ba19dc38081d10dae243419e817d03221ac455cc623134217e24f4cff1115b401c4e0464b86d22ae21a3cfe51fa2326452c893b1fe21a0c1ed868d0f3a29ec7ec84f31fda27048219057130a108c15c90ad07b2414c81f902b16ae0f947fc8ffb13d216244e183470fc62e8a18bc02f062e319c6478d671782030c32588ad0dc61c6a456c18f0f4d1a2664b81311159192e648864b0e3606344344641806e10643034317978200bc6488c930bca1902182cc97015e326420c830486271cd431640e79cbe039c72e4305858e0c141898317081616643444ab98b8a164a43ccb5707ca27a42c4887914851906156845f016a192c133450799263c0c2c68b2c8187141c06140ad81ae17e4320807501592a7e28380c294bb2aa44ee475f93e61d7a067d04520ad030e06780c3162a324250fc2a9085d100e288858116ad0c66479844c86072a3450f82839a621882067c0c30f22324c64780c317821804141830319222eec4a98b71191e326429888d508060b4c01b895308aa110c20c8601019d0c0e64c8419006e14c41814283818618042898c908187325c2fe802f0c020c6414186e31552254c5428c8f04662a345e080c3192128465b38eda8633325c2fe8319151a18044a4802f15522a12507cba30b11263649183648633325c2fe860112a60c8c017831915520c145488a84928b3b6c56c8edc91db0dd441f40138026003c4764639838a004c31c4765928a04344c6467f8022003c3b242d58cfe0b52134c26905a91a0633f8680873b09a434042bf873a0afa15bc39d056d1a2e55c868a93e72ae481849c1957240ba14ac295157909b61368abc85773d5415d49ad9dce2aea317c81d0c5d21ce4c48872933b2f7c64d40498092326a2bdc57b192d15f62be8c969157276456e47b9820e1ee2399c453026a148442442e792be0b9a313c23d115517964f18b608837179420d44578c4e325a156c7fb0e65050e0a182ac86bb115c1ae40478cf2011a40fc9c1103d12b6209820b111a12b43fd81051351264e0c1835090ef1e4443b497b9cbe39745e480de92af319c53e492598ce0a0a490c133025e082246bcc6712a62dc2468cf4514f5222e3fc889a90ef22f43fc85cc90df3ce42b3484399221b8c416ca8d155a161a203c5b103d10c1e2038306868722e41a14773955a2c1a386cb050e191c2647280768d4710242b1468986ee0dd44918222861f0f64187467d951a25245424657955a21a42c345dd92a615e22c3c99d150515e648d8700871b30d435d88cb0eae228a017c38d005e2c546484575961e2c2c451456b8916124c0b4c16b197a05a229bc039096914ae63385788a07264c55d43e5a00a2afa187d0ad061e1a821c6c02f18ce327c64c83e5005e2f04281838d0a62323c46a895f0a561e44017452b96e2324c29b4461991e00dc230852a8a6f326429888d505a6257c20c80370606110c5e087f91286033c648452b8bf208cc2f440cf8ff2326429885f706ce0da42e288bf0a56033c2f485fd0a4611e2295c9eb069a24c2067cc990a6217dc11e846111ca033c02989ad041a2c3414d4503805e2f043c88bb689ff17f458844b788461d121f2c02f1922319c28942578e86095a1c6c455193d0e1609e863e86fb08cc09c8a94865b1e44573402f805e327a159c58d1e71036606c8ca885230aa4148407b80f613fc2ae422f846604c414d881881173b6c76e8899035a0f1c1e6858e80af325c38c822500ae09c2044cc990a6208cc46a8a95118100be64b802f06d217f404484550659022664b802f0bfa323c0578089031e1e9a044c02f0112022c4a0822f05520c2c648422f992600bc044808b08aa2f041178c97191e08cc05789410bfa0da42e285970b620acc648818d151a2d841f283f515ca085c015888b04161dc41c688d085670da464b85970b620ebc1dc83dd070a2f7c1598c9086172ac442042b3992e232c321825186a224c2117cc970bfa0da42e28592831b232c4f9408b88aa32640178089192e0da45e08c8f015e08cc20c80370bf208bc0e281c704e223041b283b50a56240c076818d011508be1b48c970bfa17142c9408b812a2c72044c3690b8a0a9c2ab85530876018c1d78c970bfa0da42e28455191e02bc11985930e5a07140e383b510da210c5cb802b178a021c044808b00f2094403b822f049d095e51981e8845f025406b402f805e08bc12b8949151a180431a8c9084af32444a48a8d192e06f431a8721191e1b8c22a85271176095a117c22f192e00bc0de85c5191e11e41b8836f022f248c08b861684af04f41be422f992e2f043008c8f0466254c525822f06460c641828a9116d108be64880c392a6326464780370a62086444b8799088e02d4221402f992200bc85c8f19192616340618a8d04ae3d1c781868913262aec78689191e9e0acc75b826f04da2af47888f271e7a3d4c15d893d0cae198c13482d50b021a1425b8c8f08aa0e84853905f0b8a325c81b90d915e644341d3902107b613347f28ff116461d6c7e78fed0a62))) (q (ReplayFast.packedGroup 6 0x2614211821911760c9a03dc539005e00fc03d884300ee030c266407b8a7200fc5468449005d01de29c802f007e2f0401384550886324c0618ec91d6e28e42868f0304de3b444d68f0d1232163478c826d1e223c9c79e82bb001619ec16a8077193200dc03d8c97025a429c82f858b1fa224ec7f28ff10d063c8c7a38a170d1629ec7ec8fed14ee27cc347879d06fa08cc0c882f906f2408217ccc9720be4364853902b208a415c4c284230432149c09e8324832314e4017803f1782009c22a84431926030c7648eb714721434781826f1da226b478689190b1a3c641368f111e4e3cf415d800b0cf60b5403b8c99006e01ec64b812d0466254c3098191084a167c2b085f70ee2200408282f90a0a0c4a0c8c0c3004e14e422a8c930c2600bc01f8bc108863b2475b8a390a1a3c0c1378ed1135a3c3448c858d1e3209b47888f271e7a0aec005867b05aa01dc64c803700f6325c096823303210b4e1928ae4843311543d841919552254c64885e511960864425867708dd01ee64c8aa912a61e4445e88170892249439184270dca1b9c2fb850514321cd410889130d6627b203bcfe520be436452e89c70b023d1c3438a7b127a3fc4803868b03220dbc86c8191221a0d5c3718f470b022a3455489531fca324c2c68f031e32162c86c90a720422704347879d00ee1e8c204856514863f6c7f68b572056411482b898508461d142bc8c9080ef325c119880f08aa324c5e083e70ec20cf42d88d31158a08d443186b312ee071c29180910c46248c01580e5044a035c076807b00ed06468868f470b02254c4078a8d1fca1154649858d1e063c642c590a7107a12343d185a9081240842b289c114861a3c7ed879d1fda2d5c815904520ae261421187450af2324201fc539178200bc061834d192e06441a68c97015e08cc0138539192600bc06182d3007e325c057823308aa324c16f872d07fa165438285e10a66167c182874b08f2175445186bb19210c162998a8d19262f041f38ad711f6324201fc30508aa23b464b80af04660ddc1f4892317221c742c1802b007e2394048430581f217842cf8533060a32443a586bb114630e423c43058a722a3464b80af0466009c22a8c93178200bc061861307ce03e438285e10a66324456b88fa85a7009c29c80c3005e0d345468949062e22046498539005e325c22a80c30e7e192a0c8cc9911aa0c1416982cd006e1064291819081f31154476853f0aa6325c057841b038e148c49185990fe60ca412b80f9133d167e22a8a030976167a47dc6bb155a19ac2eb48819196324218bc80f192620f41af8317192120f622a8c930c260f9c2d4848c8fe7325c0578233044a1c7404987f28f63160c88681e9097e1d1218bc94108aa2f0455a8b05062e0da43094773932a1d121a6c0270a7211546498443178200bc40b834d0a721dcc017434d9932235401b8419058e257c2fb834d0f6219dc64847739922152e63386e10ee514e60238548857b1a6c81585d9208a23ea023c047057904b6371871a808f323c023836906ae151c6498881127e0dbc64b813f151a152c0618233178a14cc648818d156219dc2f2812d13aa1a9c0ce83fe808f151c49f88810a72030c023811d192e04fc546854b0a1211a46478233178a14cc0968c908a8b324c43087fb0e5618b2096c677158218d2023c5451102030c28488750186325c013845d191e04fc2348233178a14843098a8d0b8a04fc22e859315ca08140968c910cf214cc49f8ab10c6a11bc0234049809226741084545910214e664b813f004e030c29c82e305ca1c7464745398a8a14e464b813f0a4211742348c8f107a106c057871d005606bc0498257081e0a1a440cb151921211664888c3107724fc64886e1156224c433b8992902f22f43fc80348f1f2b6c0d588168c2716c424641298252184a1e5d04b209a0f541e783cb047201f440c471d992e148c5c846e98ace1632366c2a914420ee227dc71d16090c5e3538ae8834b06940f583fa808f0d440234027862e009c2a44405956222fc364825486c31b84202425586a21b34336835483c7414c46d40ad9922230c5588a6a809724f47f84027804e323c56e8a8d062e152c0618547127e324c60a804b0ff2324437088c3126219dc5588a87136a26ec0c186d718b63144108888106c1012e64b813f04660fbc4c88906804f324c01387f9117a305456e8a8d062e152c2a3893f19221b8433b8ab11262060c4b88a8706a2220442240478a8e20ec1cf866f03c6084201ac74b10c22afa013c4fb1926323c56e83170186325c09f8b91038e0714333883d01da02bc11985471632088c0158027015a025401a824f008e012c12a45a38baa0e9a27dcadd062e13ec09f8c9713ba2ac464844fb95ba0c5c49f854b12ae0c5c28484fb01860d5c43a44fb862e2b746498c8f192e08cc49f8d1b182a2a3447f854b01861b3c2d184fb17061e3c5a0800115a61ee4374816502ce2f141548ad90a661714080849b0c2e20dc0e38af30f9d2c161a887610cde1ec2579c67912051e3e64b888d042e2c645a18222877b22f43c7867107792b9e62d8ab3131d255e5c18c670f22255c5be86e70dca11aa483c6e3120e2a0a56ec2bd062d27360bf86eb0ba6059a06cc5630565031606280d88ba708f411985d285f319bc4e687b0856f0adc17c45d3992e) (q (ReplayFast.packedGroup 6 0x29647e8893b191e00dc005866305aa2f0406486010bf617f45dd8b7521b2417c853844519263c0c1d08a0908863f947f88683008e42e44bc8c908193327c01485c513ca325c02b8c99191e164c0e383050192417c138808881933d1c75b826f1d923b4451c850d135a3c641368f131e4e1ffc52c80571fa224ec0148c9f13ca275c2e28c931e063c3448c8a7b1fb213cc005866305aa3fcc341868b0b1a323c64b8c99068243642c985970b6244344ef89e304ce40dc5e08fe51fda29dc4f990430d26191c4c2828f0192429c1d083a70a620ccc810844300f212c41a3867503a627ec82640c99926277c4f1826712a6275c6478c99006e2eec1558c4f14de299c33a827313c226ac0a681e505161cd4332850104b2110445782910eae25e43ae8b17116e215431385910c35015e0148c9f192e2f0417480570c0217ec4ef89e31292099c5ba8983178232440c6887280af323c17480370052325c64f8233128203240578641083217e422a80568193327c22a82e9193e323c64b8029060a3adc1378ec91da238ec51c850d135a3c641368f131e4e1ffc00586631e8e296416a85810052327c4eb8c931e063c3448c8a7b127a1a1464782e90682277c4f1826720be25045e08fe51fe2401c34582eb214e0e840648fed06263f6a064c581206e4364886826717821d6c85c89791921031610b82cb0b322aec12f405780ea325c05789e504662f0453489df13c629c41a0826701f202d45ba85c50c96015c149844512fa25cc2cb81c7038a03b404a841b0612184c511877f1362032406286cc860b0c8c197859906510bae3b680b50cea29bc53385bd12ea26aa174c029193e279475b826f1d923b4451c850d135a3c641368f131e4e1ffc00586631e8e296416a8c9717823f3c49d82e90c0217ec2fe85e721b2417c88689d713be278c4a4826708aa02d42e28c931e060e9c7869021123229ec7ec84f31fe6270434183db01150ba664f845505d5022e853903720861a4c3ce8c930b1a0e8478185c51e8e2f0478c858105d23f9467d832b00c60ee40458409062e100c44a90b912f23242174cfed16ae40ac323903f130a0c1418740f98a8e325c4f28bc10c960ba407c42eb9d6e09bc7648ed1147214344d68f1904da3c4c79387ff0016198c7a38a5905aa3f3c49d85810d0a325c64782eb015e00a464f8bc113ae29a453689df13c629c481b910d19263c0c2c68f0d123229ec7ec84f30d16099c1a080b521b216ac8538293099a40847f289c11fda410c5ab86930c8e40ac168903f060a236c211874508262c344f04305860a414c090811b08950bae64f84551d6e09bc7648ed11c7628e428689ad1e3209b47898f270ffe002c3318f4714b20b547e7893b0b021a1464f802913ae171488689e313be417c4f28c8f192e2f042c98c931e061634786891914f63f64279868b04ce0d0486c837521b2099c7818581206e3f3c7a38c9717822f3c1758bcd1fca3fb45ab89f320861a4c3238985051e238c1ec881f093e0c4c2c44375a14e0e841ba8fe506460cbc2cc8ae486eb3adc1378ec91da228e428689ad1e1a3c641368f131e4e1ffc005866314b20b5459190b912f232421a0c9e313be099c4f28c9704661424285846915ca2f1410b85990a66097c33c8410865327940aa42eb8ed60aaa174ca6d13be278c538826701690b9e50d8b75161a299c4f041d399261d2c43087d303a618b20aac5c50b262b940e381c506fd01e613390b913b6104c1e484ac80ef3c3448c40479fca3fc47e88f19135a3c347918919142e29ec345875f1fb2326478c8fed16ae29dc41788c4807f0cf43f7856e805301e464f8029193214c401f8c8e8053011c0ac8c9f153e2f0403c8329151a2524647807702aa33442228531192e08cc057829319260b9c6498c8f015e08cc22a85b103d212ec1988597038e07141fe83e906ea0d04491802b0052239422d42e785ce29e438d42e796ea1e643828225100214cc01a81a511e6099c35b8c9081f31cb407c429388aa0d7c2d481c3097607a2004caab18662334004419185b223b20acc027193d011e0238c9e80f301e4647409b993e115404d4079978201e464f8155808e01dc22285310f2201ec64c407980f2030c64f4079993e011c01380770a6232644a480788137411481585c5099d01e664f80770a623f3c7a38eb704de3b247688329147214344d68f1904da3c4c79387ff14b224ec0058663073a325c64c884308aa08cc03c84cd193d01e603c880107f222ec09e832680f314c464c85810d0a2aa464b8843151a3f3c2978529193e115486c90a704663d1c5e0905f0b163c647f28ff1200e1a2c224813d02b2055476d840913ce29ec7ec8fed16ae27cc347879d062e162424f902d03222b9464f8c9717820b9c17482eb00f20a4c219855d01ea16fc07685e1038e148c04d81c308620dda224cfe5221a429c64b82331e8e08942998c931e060d347868c39186a246453d8fd91fda2d5c4f9868f0f3a1d14211898520ae13e482243778e12181a1a6c03509f50ca60178047193d0c5e78c8506862724fc78c8c9101d624c42b289b513761f8c5214305a0a625bc1e78a0f093d0be63bb892a84fb09f42b242bf8e16188a157c6af10b503ae6488e4b01d5086615f82ae80f725246338b7480ef01dc03d8b4c83231154853904520ae) (ReplayFast.packedGroup 6 0x3c0c7888f271e7a2964014881b1472146c1868f0d123229ec49e800b0cf60b542ab8fe51fe21a0c79185490aaa056464b8131193e049c4f289d713c640dc2e28079013632647e784550b0211e47ec8a170c623fb43458b5713e6410c349864701921db410b8523092a15ca064cc990b023f947e78fd91fda2d5c4f289d70b8a115431885b101da42e481b910d12a6324c86c90a7074221d42d2815505a2408482f8745205629c4211903f16ea236c22290530886032204dc029192e04c4298817f02c101e601485491926327c09389d70b8a40dc88689e313be27942ab8f470b1a3c6475b826f04da3c0c7888f271e7a296440d8a390a360c34786891914f624f4005867b05aa3f947f886831e46056464b84c90c6201e40148c97026214c40bf8b51191d01e664c8fcf179e16047ec8a17214e3fb434588750b4a2d5c81089f3013640ac3498647207e0b4403c905f0402323a03ccf471926163478c8eb704de09b47818f111e4e3cf452c881b1472146c1868f0d001619ec16a85570a9232645e790a7097e43244a990d90aaa150464b813101f2261421182b900f242b41738c8f07b211141e5905282c32d446474127805215246498c9f0aae3d1c2c68f191d6e09bc1368f031e223c9c79e8a59103628e428d830d1e1a246453d893d001619ec16a8fe51fe21a0c79190d9192e009c01790a70b16096464c8fcf0b023f6450b8fed0d162d5c4f9868f031e00a42ab8f191e06206c75b8a390a360c347868f231e8e324c2c6826f04da3c447938f3d14b2246453d893d1fca3fc412c8fcf142e32642c08fd91fda2d5c4f98a8d0a92327c0138455074200bc554858b12a6325c09884bf186a246c3a484d703d2269c09d84c50b6216a41f3874f221a026c82b812704e2323a093c02f0b16324c2c68f191d6e09bc1368f031e223c9c79e8a590052206c28d830d1e1a246453d893d001619ec16a8fe51fe21a0c7918a170d1616047ec8fed16ae27cc3478c9f004e429c1688aa912a6436482f89c7130a049c211869d0bb2434486080790f9205841a6418f8516063c0c88c8e8517417c3ce910d01361dca138cc9704662e44057880111d1096664780290a62325c098817f16a1087621c899a8403254c6488c97026229cc5388b9103222dc4415841300722b320fec01b0032007440c41d3a00e1a2a0e6ca430b1a324a0d8cc9f08aa17141c1415982b2030c4ef89e304cd06ae2c08fd082f7325c098823316a232440bb8ab102f608aa061c0c3193d05660ac89e313be099a0acc02902b2063c6478191992e02bc3d34159832200bc2c58f470052206c75b8a390a360c3478c826f04da3c4c79387ff14b2324c7818f0d123229ec49e800b0cc60b542ab8fe51fe21a0c79181ab1f9e285c3458c990b023f647f68b5713e61a3c0ac8aa912a6429c86c8c9720be1e74886809b20ae2614211874512361f1c4d341ab8a6200a464b813102fe2d446474191805215220bdc6e3016d055664c8fcf0b023f64803868b164103e67f28f1919323f3c5e940c5930e17ca045ca7314e2173202ec2d90539011e64c893f13321852022cfe50b022bba014c04700521fe464940299926011c45e8c9f008a180406285470f222e3467d802913ca2f044eb89e308aa323c2e2808b006e03e42988443192214ac10e82010b2e179c49b81af00ba168424988370faa06c40d689cf152e0832045cc9f0052011c3c880450c0222f40458c99129232443708ab1016d03e605980b4818b00a402389e313be1bac5e080c4811729cc2ff4045808e01143fc8c92808b022c07c8c8f008a14c45a6414d937e169a07cc029008e2f044ef89e30dd6031645e8c910dc219dc23f873b0159022e023808b0f2200a45e08c9f008a27942238c8f192214ac06281548117011c01488bd178232444ef89e310761bac4f540458052327c4f280450b8a03b2022c02913ae327c75b826f1d923b440148047011609b47818f111f9e3c640058c930b1a19ec7938f3d0d02324472582630a1a03e42e289e508aa18c42d28875204211e41d090a7206e26b47868919057624ec2a387910aa633ec8868c991782277c4f1807b0a561b842228c8f1c76084c0fe844301d61e3c2b28567029a417c534843b03221cb41d7852307ba01142cc414d9fb243641ad8311077a01e207cc5470f2232645e08b8300f5032682688f1035627ec430862e811732640238bc119221e444f5884480af044c22540478052325c64f808b00ae44340bd8f471782032430085fb0bfa43644eb89df12a6099c05a844716e22dd485381cd19263c0c222825f088603e40238b4d191d011e2c68f191d6e09bc1368f111e4e3cf452c8fd11276002c33d82d5074240dc82f8bc11d923b447f28ff10d0628e42868047217225e464840f9930621c464840c980ae00a464f89e51002171423c408b8052015c0bd89df192e200464f89e513ae1714064826721b23f3c64c910d1e8e2f0475b826f1d923b4478c826d0016160449f84790c0217f42f38455016a417c6498f03074e163478890210cf63c9c51c839d1e7a143452c89ad12763c34342891907b629ec7ec84f31382022a076c80108f1032668d85fb0b25015e64f8455193e00a44eb910d13be325c02b8c9913c6099c81b89531e8e3adc1378ec91da228e428689ad1e3209b47898f270ffe))))) (q (q (q (ReplayFast.packedGroup 6 0x932295c13116a114a64eb867c844b14cc45e82248a17071430743559e32163454c42e58b6218c20c9c193193d0b8e4dd83548327119c2fd82e305ca148c246416f8326040c0b7450793761eb2282cc670da1140630f80750c0d13ee2e38455124d13e664b89230a4d0d3681590450d261e7434d834d0bb113ce64885330d76176a269cbab16e1133e5ab887913863fe2266c3c520a5132635d8122898f2544380417b8b6a05ea25fc103032605a225dc135109112de08f811d0fce32421fec73916962bda1c5cb0115fe0e2a199c20b0ce21bfa14ac2951db609b41378eb719ca3b72182c333193505660ac8c9a85cf0b9c64941918322326a084c10907f90ace46f82b281170044182407d80fa022a242cc15090912c65d98a4480bb01746474127824e3242256c641191d127e4648ae6891b192c64f447f815e241a23bc52b192d11ce43b8c9688d32764576444f94ca326a14fc2c5053d01ae1b881c7014e01aa10dc36f04350b7e16f86c08187030c64b4449801e18e2220c1070ec9007600e80191131007e011801f113110e67e889731f9d10de5ce86ee813b026404e84d08867097c58a4431a14e12da181c303193510761c7842906a910462ea84c6881320042ea8592880b18241a040ef992219c436e847681bb26842eb40db81ba2de406d845a812b03bc04a80dc8527114c30182dd0525100e5d98aae87fb1d1c39443f793ae152a1f4c6e107972ac405b43c9975624b446b432b86562dd213ac2a104e90f062928b50872b113c1044377917e2ed4573429f853e09d21bacc9f06d22f0a1adc7690ff21b1a1a6d0d12182108c4c283c520ad094649f8250868f272c268431395920c4a145c28b04190246106828501210d0682a83d8866715bc527432b9aee2dca194c52115a10c7664c893f0cbd0c5e64f85c50d7a165a10dc47304350c4e5d68a1a86232624516430f992e08cc21b430984120dfc18243078ff616ea182c8d312fd01ce4a48a7f191e01cc1ca42ff9e1a3ca43ff42eb992e08cc4c640cd991e08cc066416b888a2e2c0b542c18876018e153806280cb1904032805c856728e43298ed1061a3c3c16082b319250ba65c28b7285cf13c437440459f9e011216cc9350b8a18c2166cc9b13c61b3a15ac41d191d0aae326889714ad065e1b1819714810a662928892852714844494291929a1ee410542718dc209c2062cc9917260312145c45b0532136a141cc9912820fda138c8bf111502ee37080ba84b30f6c346424184821cc20acc1590349027e05c809e8493052c3018848813f027c2694201855218a20f4cab112aa02da0efd0b9074220ca0c8c3e7067a0a0a0c7c783193102162e2808483131aec19e8911186a28d20bfc659041505ee2e08ca882c3171443f4159993235a44f1825f083e153a0aac5c10569049e45f83c080271714009410f821e139440540f98876102a06ccf031e1a036464940ed8c02327a061c6251a6e17a203ec1e103be2cfa014c953191e00a464c8531192601f4061407988e22dc2014cc93178201e464f80c30052180407685fd14e621da076cbc100f200a464f860113e2324206ac2fd14fd030e01480c2819324ec4f44029978201e40768029088a14c464c879100f5022e4f182a300f501fe443888316e100a66478bc100f203b4093802913be278c1518bb680bb00dc20c85f8805300a44a98c91024e2f0403c8d6918ce1b84558807f14fd00a65e0807901da3244014855701aa206c75b8e4b04c6146c1868f1904de09b47898f270ffe002c3318c9f19263c0c786891905760b547f285810d0e115409389e5091a16a481083db0b6615042aa85a501ce110c45f87f90b1a275c4ef89e318ce1b8481b805d0546250c35f81370c96022c71d878f038a071c46c868d0aca159c49e8ff1200e270482190570192230401b841902ce0a1c4cd40d59282319c4f8407f993223541668037178201e445f8029193e324c3fc812713be278c63386e105461afc09b85cd150203e4044407d8052326401b8bc100f2324445f87f913be278c63386e1026e273202ecc9f024e27940768949178201e43fc8155083622fc01489df13c6319c3708ae714d20a8c2d589430d7e04dc223807b0116104c03e80d5170e085c32d8aeb0a86156c21d805d0a462f541168bd903120904002860f133e034c104831d00fd055645f89df13c635a463386e115ce252415185ab14fe01ec2098aa5170e2dfc32d8c930ed21fe444d889d1956303c60f885917b22bf4124412781da00bc5e080791552319c4a98c8f024e326401b8159178200a403c8c9f0aaa049c64987f91922323c64c803712a6319c22a88bf06c2144c37081370d7e109c20d830707fa059c2fc85f70b6605520acc8d505fe109c5424155818e266a093cbc100f22c5464840f984662d440e38451174d03b60148548813724fc3fc840480f300a42a490d90aae3f940ac8f47192e206c78c8eb704de09b40058c931e061634788867b1e4e3cf452c82d500f2030c64f8a390bfa180428d905f061a254c4eb8f0d016a2dc4223910d206e3c8c48c90a70b8a29ec1d083a7127a40847f8868307b6026c0148c9f02b201e43008549192e17f44a98ced16ea11140bd8c8e813732647e785811fb2285c7f68b570ebe42e4586830b192101e67a38c930b1a3c6475b826f04da) (q (ReplayFast.packedGroup 6 0x25e331809681d708cc075421f94b209a204bc09704d107865d9834a81db078434080ed1d6e09bc1368f031e220bfc51c850283c303b475b826f04da002c3318f031e2103b6076826d1472194a076c00b1e063c44331839d0d023d1417f80ed1472194c04c8c9309e21a9464f40ed9e8a3d1c64984f1193e06f451c8653013232443bc82450dc208cc098821f045a03b42fd86ed0b2a180c402880312a6144c0f087c306651436131865289e33c642c685d88177319c05d416f8a6205ba05ec35d0151027e05e809f0bed030e11e8233018513560b88388899b2f5c20040fb822a03ea256c2330959073627881cc808b011464c4477a14e1a3c3ce8767086111d637a86f1134d11b6305896e87870f0c3fb878488870e3c21489b08867171423a43eb95c6327a1f2d0231936182c26643bf8ff222742d54377927e2c121aac6a710c628f431143478ff222fc364430b91ce2d5a184c935193d0a765ab83e514be162211dc42d047614d213dcc910db61ad417c4215986a2872109cab107d507c63ac875702c3119c0b041118222139426a41c193a235044594167856e181410c4155a0962924826413592a627fa099c79512ba21c2052c3bf014a00bc64d40eb827e0fba06cc953061502fe23b8c968173254c0e040999d92170c282409785fe296203bc10701fa164201dc45308850096012803b02cd005e44285648023005c0088c9f08da0c9a021c6830d0a297c7f840158f423242007cc93026a392c131850301b232440f288c3191e003c1aa8eb7100238ec07588d90a1a397c72e8ec90e2a1c4c0aa81f1002a0034008813305be00ac0218477065a319c0de82150612240c4508c9912be0ddc15380bf06ae24d453e8c9a802b07c40aa8e4b1d6e098c28180d906aa07940078c8f026a38ec46c8e5f19223974389871501d6143476488c3100201dc00a80b9012e257c1bf8099193211dc19681bd11420ddc05f4097826a392c75b82630a0603641aa81e5001e323c71d88d901d61434764815503e202e403b80150f22174c4ac8c9110020a7404b8bad08ee084c2b0827b1932037c354834700f502fe2ab85c5085e09dc042875912f6037c05f81c886ef319c3c88bad093e0cac5bf8769086632aa1a3c10302d502e672582630a060dbc03b4097812e17142ab8347017215ca0f8ce4b04c6140c0f286e11921055672582630a0632440f286e11c96098c2818c9103ca20040aa81bd08ed05564a985c51c96098c28181e5026a1e4464785d31c7607c472582631d6e140c06c80eb0a1a3b2446c8c8f03ca32441aa8801042607040aa829b096507c66338472826b392c131850301b23adc0f88e4b04c6140c09a880119da079423b8c9083e33b242868e3b01d504d672582630a0632440f2800f06aa200409a8477038e17242af413586aa254c6488e4b04c6140c0f286e1026a03644618c8f1d6e200417c867715621e4423b8c67065a0c2c0e08bb31c7606f444e88a1055224c446c815b09661d2c38b87d90baa066c0f883c11932186c64d8a8d0602168c1bb861e817302e406f461f983e107230dc357077e0eca2d1c5490b8a02fc26d44f79e060bfa219cc1f09ed05563ab8791118616bc5d686770fb2066c4a98c6711ae1e6c5ba8adf088a19345a880391932168c43984330d6a055464d4613956224544aa89a68c1f2ee44bc4607947214321afc35f0c4114be6338a9a895f2f6c64c435f851a12ba007c00f002e01da0e1c35f0385009e12f802688ef1e4423b435592a60d520f2cc971e8e14bc53d41c186162ecc0f2893080ef148c46881c100ed1416768830c86ab117430384710a090aee52c82bb0a5e3d1206ccc931e06036453d8355037a3d12303cc971e8e29ec2978a390a051406167861c87f7326c1fd8a910a010c064f283690c6906a62fc80a30601058e3558163035219a212dc1bd0d1108e612d8363047203844fb42ab8bf223941554457992e22fc22b40138aae004a301cbb312a62dd22ffcc9f0b8a11541d3458f8592163a264c1071922232c4398aad099117a65d98af08bb33c9c79e45d1968a2d1c65542e988d60ba22e6c74b135d171e64b8c8f0156327c05386bd0b8a0e9a2dfcfe50b022e3a2decc9f06ae21d22dac6e313ae271a2d7cbb3130116ae458889a817f02fc1d943d787ae327a2d3c1050d550b8e33682e28b47252c438459f84221cd4359885c89fb11c427e8a928b230a8c2c8459592a614122c8cbab11ad087e10f8c9f08c611942288c8e815b19dc05643458b520d122c7c51f112115be28f8848843f15bc64d821f042a327c2d489328aa3147c2a885168987130c3db81648adf15bc6474579882626a21dac3b5092215ca2b7c0af1922159e633895307d109ce4ae8272806308343548031035d056e0c185d102b60842267cb57099e3fea20fc869083e29fa2a3c54708ce13ba2b0c96704120c942aec27f05390d162e283448ab7041439786ca87af17141eb4553992219dc0ce440990b61024429454f822a0e22062c65d01890cd633587df0669152e39b8b3888d32b7c23444018d921bec2008ab68137026c45f86fa8a87227c496832c811702ac016808a82ab232c3ab85a310a103de6488677156a232c35d85d681eb03dc07a858f02a914fe5d5845f16ed0c0647285af060114be0de807799263c0c03b424d846e) (ReplayFast.packedGroup 6 0xa246478059047a07f440c80730f3d01fe6478c99192222fc63387f90dc204dc0118c9f00a617143dd86bf006e05cc326407386c60bf4039405380a601fc64d80a280ff014c0988c8f19221fe42f2807f1922323c02985e51292026a03fcc990a6224dc2958105033601fa051cc9f088e17141d3407f8dc222fc3c88bad0eae0cb42bc807f0fb219c4209409b98ce04c445f8791175a1d5c523832b0f362b7c209844510e619c401c87d9033606ba044c64700d2410a03ed0370d221a3482183c52042189203bc2b1078101a62ae86290ac5014e64887f9017d00c623e81550151008e01180311922327c0de85cb06ea159c3258c9a8063319c64886e10c25008e01180bb1921008e01180310bfd008e011805280bf1a8430082b880b7327c2fe836908aa15f202ac1fd19320f541e78adb08561aa425f89bb0c9a111429b4031806232644a98c9b00462eac3fc8c670aca324445f849f15622c54199807d00ee19cc5c380e88063319c02d8c9f00be323c0578953004615941198bab0a6204c401b8897083223940188c9100ba12b464d87f915620a1402a8333013601dc58485aa80ab08cc44b80a30bee02241fa805500d102a63f287ea80bf008c029405b8046016c6338953175607fc3e0405b993e02a401180b5193216a41ab805b0262254c5d58c8f046607f464883470ace2ac420a8255047e017a05ac05b193e04c46478233032e159c64840a99936159c648405b8046014e6338791079211ca011c02301763242011cc670ff21e4401185ff0af63242011cc9f00b611542e2829b214e3f9478c858d1d6e09bc285867b08ca144c27880531f9e1a0464c85810d0e25043c88c8f0636443486c903720420f6c05481310bfa08cc01183d50d1a123400782bb1fb20d4c7f6904316ae0e42054c7910ff215ec6484071957a3c0c786405b80a632644a08791176602d2029c31b0ff2323c3c88943193e0da42e28419006e0a6c2988367192222fc061846111ca02a435589210206016c1068bd10362038c02980e10bde124c2528a33034600a403843539fca012c22b431b98ce1fe43c8831b0bfe15ec648431b9936159c64842df89120c6a011c023103108e60a488d30da61f12104c4590a9d02f622a84ee80b30d7464782df08760a9c2ab801308aa106c2e2808509de02f41048353141a137c02c82390bde0b2a1cbca4302dd0c2e79184690cb62cd20b7cfdb1fda0c2a08fc233006e05ba054c367191e106401b8531152a02a41554023897e111427e83971061008601180210905044e08981191585006e08f81211585006600c801b0905115e45681ab0c4904ee2c88c98825304ec0944425a21a40dc47183d920a616f432242898dc2115a0cbcc9b06ae109401b8531051207f40cb42bb8a2613dc15d42bd87b61894347879d05790abe43182ae8ccb38ec64782b1006a25ea32ec4a90d95196e00f897a8cb319dc64844098d5e1022037c06f089105ae0b58b40853b0a7481545d39da2174a329c8630d5a1b1a325c44714a110c65ab8562872340ac82b903f05a2414c46d84308517043c14540719936109403883908a6b012c29a46259fb2189230acbab0c29190659a86a28c5f171422a86308c4b154431745a7966618921a6cc9b20460d322bec5c506ce0faa23bd10d08ee16f4810862e8acb2eac3cd43b1993e1714233863087330cdc28b428999360a242d483988723326c14485a9072109960e381c50b9102862e286bd09b501a603480a1076106d66498c1504ca20742d3862c8197032c0da4535915a22a42b2452f992e1b842be429b88aa0a6a20ac6e1082a109c297451189e23c1417f43b79fb214d21b0c45d06c10ec61d88d0d076d0a8e10582a313510b5e0e3887c829f3f6c28840f585ae053c07a446d93ca164a1f2c46d07c918e662c8ba9131d12b62568c8e8bc3325c1158ce30bc1018e2e280628907120c49c456183a618a42b0409988ca026475b456f9d9215ba317c8ad0aca18a652f8fec8c4f022c104462590de1fd230fcc9f0b960dd230dc30907ad15e64ae85791311185622f87c088cb119418689ad1346181a309cc970f2215f22eccc93142a16322d3c23d0b4d174e40d830c8b6f2a945458a868783206c599408d8782023447743cd97261e5a1e3c6a9078e0f344cd40c5818a326201fca3b0fca00fa2d5c0fd12aa2a8a2d1c5b7102516563038b32829b053439a459191fe2a3430a437795520dda2c4c953109d02b664886e10159016e02d8bbc840f081c18689ad13461ac22b7c50d1da226b404c8eb70d61025e3308096843f142c289866309e2087a11cc239191d0976286825c8acb40244e04563a01227ca2b0d0090d15157680389f2808724f40214551927a3fca2a1c93b008514d649d8ff2852b0a54788451b852a3c4a005c295001509b61368f108a2709b4789450b84da002a281c8d90ac5130e46c856488d3236478744659472146a131ca390ca5081e131851a806304c401841ff8ff2150a0fbc1ff03ee081c64c838f127e063a1bfc10d0c250d86164855081eb114c2b740f181e203d2173c37f0ac10ace15982e684b7096c64b4345820a130a162c2c50ab90b2e1ab8344825f1194285408b8596022a084c10d021103ee09780fa86ab1acc1aa434b928e11a2056c0ad19210cce49f8a8d04be0d82116cbb31261))) (q (ReplayFast.packedGroup 6 0x1ef41a2814d09450a1e2c18c97038e071467680af083223043818287146508e664b8ced19ae15542a08455038a17140d1836f064a065c228802d085e16e43818901049a036c2fc420587121d0c06d84210bf108060118c9708aa17146488ced07fa04240d1819709a20dbc0c58bc4832f0aa406c418f9fb23f9451583a1214e42e481b804b08ee0f5450941098046325c0e385c5030208e2064cb8b0402008c64b8ced07fa171440081c701ea11540de8c9108d217945c589530846120c5468f471e0611f413684f114b2163478c82b905aa06ac2de902107b60a6c853883101be1204299824b040a121c06485c5100211542348023192e32442f289530846071c5c5848319da071404184b0819302d406485b10b4a20a406d80a902122414105807512c60e02064c5c51002115464b85e512a6108c2438e4b038e2e2c2418a8d19da16f48108ab103460b641b4830120be38ec6278c59070e079404d902b093e102c5468953088223cc1548303032e063c06484d1136e265c3ac819d11d202a40f98488893f082c39781090bea208c4b680a90eb21a3c067882909a21e744c28c0f05520ea4212838f21b22d7c4d8448986b20fa2243c42f09b20aa43ac84411041120664b8ced100217141b28bc508fe1f14240825e8907052c469865500020a845e0820b09a2120639789c487fb008c1198c9687cb230414343cd992e33b482f879d0d360a8c15b82890a1e434452a8985019e40ac5ab8fed08ca07947ec42019782152432a40c999320534064876881eb1df40118c97038a33b440085c519220f3423485e5182a20a407a847115a62b54235817f042e156419283f081eb11544008469182a20a464885e5170a17144a983e50046325c39e83cd08d232442f28953170a17142738af501ea080421743e5993202a447f842307fa0424217825f07c90fc62b983ea87cb0aa4148420193be08021e6c469182a008c64b8c910bca1cf40e28ced0b8a0f34238846b042e0c941f582a107c90f364008c9710522e140e381c519da17141e68af719320a6c47e88f7046603d4272849509be13840d1836f064a11444698bc5042e00b410581090422000c10688e5084210b412040f588aa33b440085c50ae6148c10b80f50416286c1f885f488fb392c28644738dee1be442d44698046325c64d8ced0b79118686c850e88b3413422589fb1209115e4a984d282ff26240bf444790be262429e817e880718042fe8aad0a510e4686884f486730ce464c43799172233c65543218dbe19220a1c4f5072104a6190802b06f104963a087630252050c092423f8b92157a101cf190a6638ec4a08b330986080c25b823f0cee100a211c6df0d290d36208862c83870e8485c80e903864364810834c882b1efc141440b993225042f5439185160e4203bc7a50c2100865ab802100ed0fd655a86df0ce613ca1a6c2a320560d321f9c1f50416072c42d417f90d205fa1bac41906e90fc63ac8bc109b10dd6460840a8107152419b8082828b325c0a281c5044101f654788a70bd9012e0258fd900fa3fb43ce8b570d3601641ba43e990c22c4a034c55d00d216044b043e58b2e1254217434d856e40fc1a6439586420e521cbc2071e1a3c6455e858d09860e5a18ad0a706290f663ce898506c7429c85c83a106c50f263b885e2869b078c1a643c5903614121ddc28904310e4614482b686ff0b0481f879d061a0dfa19cc033067217da089d03f02262caa1c3c81b01cd0dfe34d898507e10c56856831486bb0a8c868835d056d0dd61518985069a0ada1b1c31b07e10d762878288869b24241444347856e01b45148288862b429c18a88350a1e0a2415b83f306670c6c1d0432ba15a0c520d5cfe50d0e06ac2a1431d9da226b218dc4230d390c5621190c2861b411482c42c1a0861a4215ed04320b10aee285867a8017002c33d42b98cc219ea158c00b0cc50a8e886864e851744343284289a21a0eea12ec3870629080e3328c9083ef104c151406f80de327a01fca37007d03864a780e0823f04c408f41c38386327a0d1c62f193d03fe07f85aa832f080c0fb410b82160dfa07ec0fd01fe1322079c4530b1d03c607980f080e701cc64b412f826e140a045c139025d0036006808a82ab14d41a9413788ca11a2093c825104e121a07dc557051503a629086670975039e12e830c80ef2d5c267801b096601da071c3db0d1d026e64c8fcf013503865548913136502ee05d84e901bd035661089a481932a2c0c7402380463244556865919221b8409340c3838a03ea02fd0a7221a327c816904520ae2614211805f215a0f641f285bd204102fe2c08fe51456074c85c83a1214e44347ec85bf00d20d342c582bd0b7a4082054cc99171602a203fcb8b1052197a011c07f017e319c4a98c9107d2008c64f807f0bf61ccc011807f032502fe64d85fe8177037c27580e6816b3f3c64c8fe50b020322054cc99151a0c72051ce3b11c1026e7ec85be80ff01cc6484023804601fa044c08b05cd01fe05d8c9080e71e44633852e80b340dc044405389421204318402380fe324445f8c670ff21b8409b8023193e014c2e28455021e0a6c2ab80bd054e01644a48c91117e319c3fc86e1026e008c64f80530b8a1154087829b0aae02f41538a8d0602323c35f81fd10321e7c16080d480b3326c1ab85ff0b52) (q (ReplayFast.packedGroup 6 0x33b4400823d046e07e41f480f101521d0c43182af048618ac45c837905060e3c03b404d93160abc054873707d2152c41187ab0505012e0118c97006a02242348557017a139c40088290b9a02a201ec4550b8a060413b403580b632642348a8d08162e2c7e78c911562254c0118f47192e06f4781847d04da13c452c858d1e320ae416a81ab008e171407a829b08aa33b4400805f0c6216c441480a90786048443083e904661f2c48284b3114e01d471d8035004604c464b40359c96039c0f2804b0046325c67685bd204238ec64885c50536048425984550c6206f440082331c96039c0f2809b205616942d98f471e0611f413684f114b202d47f28fcf1456163478c82b905aa06ac64c858103a60e8485390b9015e1c0c4c58365049600f481f8035206d00f6186803d16ca436462c8a79017e1a3c06782d10d360a8c15b82890a1e434452a81e3207e1c6c81b403d812a2b3c215874307e201341f6803c812b032486c819301aa0922025d05f009643645ae8b650cfa02dc4ef8a010be600e43718c91156202dc0118c9719da11542e286310b4a06f42f288010e06262c1b280c1145e072c1f988e907ba11d415486f301ae0254217404b9fca28ac2c081d30742429c85c804a81ab146428e8435133d0326853868f03c60b441b140bf87a6091c2bf405f80b6008c7a38c97037a3c0c23e826d09e2296407a8ced193211a45468fe51f9e28ac2c68f1905720b540d5858103a6254c02385c505360e8422a90a7217232441b4830120be38ec5b290d91c96065c21784e501be0e1c0f2804b817e012a02dc0231e8e325c0de8f0308fa09b42788a5900b63f442c68f1905720b540d580f519da16f481083db192211a42f280470b8a0a6c22a81c7038a200402f80230262325a02fc08321b203542d885830b42169441480c9029a392c82f805f0dc611442b984e501be1c6c0c781e51c760e1a02fcc9719da392c22a81c7038a020c86c8ab112a61714381898b06ca092c0dd80c100be2e04420818b0552298a02fcfe51456325c67685bd204222b482f85c50536429c78181bd1e3211f47a385d303ca3f640c78fed0b162d5c71d868f0f3a017c577881b023e290c06f88e1166503061258ab108aa071c0e28ced0b8a085c36f867307ea0fac2ed82a10ae60f741d98743018215a206ac023192e071467681a306de11443818325005a11542e28c9101aa2f141258197085e138426f89010bf2036c296824c81ab008c1198c9680b7008c64b8c9108d217945588953008e071c0e2805b02821e243c0853d16b62d8c12f800103ba269c33e85230cf205fa02dc469151a008c64b8ced0b7a011c22a81c50b8a324406a810900b600044ef81dd03b6114418181230046325c291802d19da2f140e28451151a32445588953038e20041b48301042631645ac89b108ea269c4dc84c5136e215c33c81f312060d6417982ef05e21dc44e941238c62169422684550046325c0e381c50b8a0d94125856d01b615cc4238523005a1dc4178890280b7008c64b8ced1922254c21180d521723d1c0de8f0308fa09b42788a5901ea429c22a83a1008e11a42de858d1e320ae416a81ab20420f6c0e381c5010643640848e4b151a179455885c50536200410581850b6220a402d89d7206e053482f81230232048422c84b30d1a38ec3ce83870d3607941518353068d048e4a983510459016e2d285b10396008c64b8ced0b7a11542e28c9108fe262c1b2824b00b619f41098b590a0e1dd42a281c90ada048c23a4185900211a40118c97192217944a9842304161cbc41180f508aa011c67680d5038a04245468ab103460b641b4832508fe02c401687031316092c0c28c0f10ca20743b88421085a0bec17b8814830b06f42f2820b03962004157895315622a3467681a306022d642838c59189e115416c836904260e3c4d586f107e6072439a88f9151a16f4558895308aa068c16c83010606313c62c8b5903ce13020bfc8c10b09053664b80af00b60d92091c0db143d016e64b824b08aa071c0e2805b06ce2304143802d1206137c0c341098212077406c4109900208f44a984230bca082c39789ef045903560118c971922254c2e28455038e0714400814903f6083c4698325062e0ed42d882f105ea1dc440e84c5045903261198c96808f1df40118c97192211a42f284551002171406482770eb20db44c4808919322e2c64c8a8d0846082c22088f3008d02260e381c5011103264a98023192e324423485e5038a20041fe80c9193203545e085410aaa15245bb87c1088a31640c282390b62168408486e308a200040a6872f0b75042601188010e06240401b83c881ab008c64b80c919320ff46768455038a20042e28109040216842d280d50e5e17d43ac83890e3e1f142288523178a00b4125824101b610842fc40d59002008c64b81bd08d208042d8882901ea16942c1895308aa33b40e380c9193207147a38f0308fa09b42788a590b1a3c6415c82d5035616f481083db07fa3f440848083097243642e2829b1062037c64885e502fe392c5588c97037a179422a8ced1002171408382170dbe19cc1f5805b03d238ec13987c520be31641c3875903ca063c35d89d701aa195c1a1812282ff082c00084510a462f14381802d0496062c102414d971211145588953041605fc33982731356) (ReplayFast.packedGroup 6 0x2c5c37e4045992e02bc2da8059206e1a3482f8985051e02ac09885c503460fac2128573076a43642b5850902e60272019cc911562008c64b823304b604c42938801131601145d586c900662c5c42040458b02008c7a3847d005a3adc7258207192e08cc12d821f0a2613c452c807d1f9e150c7f28a2b03a604c4293800f013601a401a80550d1e2a3478181c7038a2004187858d1036324485c85c50bfe068c1d090212056033c05890a705a21a6c05f90d901d2417c4c28a5521a2050c0ef90ad107240fc30590370096011205fc3a1217216040118f4708fa00b475b8e4b040e325c119825b043e144c2788a591f9e150c7f28a2b03a604c4293800f013601a434785ff204240ac06782d10d36171478181c7038a2004187858d103632441e682a303860adc81b82890a1e434452a81e30c1601141018a42817708cc0988029105605dc14684a502d502c647f8053170612a4037407d80fa008c64b800d005a02c405380828163008c64b81310112149a041c37d05cd01f601a8023005a325c0988a8d006e08cc12d8c91156201f44f283711a1a0da41b78301016211fc390822309f2313c62c85331002020c5d582e309ae100436480d110d235143a986c70ab6193423a819b16021832041c023005a00dc64b823302620a6c29882ab05e2219a03ecc910046325c5588035151a01f404180af01561b8c54d8c4f18b202ec5d580d11922008c0168c9702622ac401a80ab0b6208cc12d8037126e0df43268095020a1294228819b0052171419382a11002137431687590d4e00cc12a8b030c1902ee011802d192e04c42e283eb0ae602562498936810716c46488023005a325c0988ab1006e08cc12d8703061e149c4c5824b1002020c5d586c904aa218455089370c9a04140cc862d12021dc2041c02d0046325c0988527061e00dc1198131126e1934415849309a901f631885c480ef43641ae406f96821aaa030c8cb05f101362e28233026207f4061845b0ae61142025c203148500d60118c97193617fa019c2e3099a0952010cfe500463d1c010402d92a6008c0168c91006600d464b81bd034e013430085fd17562ac43e080b715c2012a026c023005a325c0de8245044205242e58c97037a09140a2832508f1011e627807c805b008c01980351922325c0168047029617ec1b0804d1931016e55689d70311011e019885f006a32440118c97008e18042fe85e500c1011e0118c97005a011c6488033006a013464c800d00b5018630a81e90dbe104a02dc5c50aae0a9c22a83270892045453a859a808f00d40198c910046325c044804d193100b60198c9112a62ac41e88023192e011c6488033006a013464c85fb0296217c5d585e500b600b41108533156221a4223896b0ce603fc0c1890f04221d3c46e402d838a071c19b802c80b72ac422e8bab00020dbc13f805b0a01011e0198c911562254c1e8803319222ac45d580350bca25ac07f890f088e011c5848afb0b9a00cc64889f90421011e2f2853d008e217c3e1853e80b725ac15480fe805b071c0e2852311a6085c016820b120619e4085404d8bca2b1c4a9853d084625aa025cadf10d1011e42f896b10d2011a01ac03508a901064678ab30c7100d60118c9b192e0e9c2e24033804600cc64b824500b6012c01a89e514960c3a01ac95319222ac401180350066325c122805b0096171402084710b2617f405b86e3061d01064a98023006a00cc0d3805b17661f02019c05b009632440118c9700660dc41b780410026189c64c8949151a0c02020c03306d2417c0118c9706de0dc4469804b13ca32442f2805b009a408401a85c508fa3d1c7f28ab1149619f41908e3b0e063f44076804108e211ac14d80610bf617c42f390d900de138405d81bb012a1a1c28983db09e2296451588ad00be40ac5ab8fed1fb22af47818f0c80df10bc15480d880c3008c64b836f06e2234c293404180b6254c0118c97008217ec5d987c08083016c0198455009627941b48c91156219f464c8023192e0dbc1b888d3006a17142cd806f0a92020c2248493041100ce0118c97008200d42e284710b260e0c2d085f100c2155c277848b0bce036c24880330bf60972030c02308fa00d4648804b00b617940208c970b8a11c42c985fd00c23c0c13684f11e32163415d8f4714b20b541c185a10536417c2fd90d90b62179c2f8804d20423f940d58ab112a60f6c05b86df0dc638ec03b8b8b19323f4451580d90552077421781f509ca137c06d80bb017e0d2446282310ada241205fc8ad00be40ac5ab8fed1fb22af404a8f0c80ef008c64b80350b8a010423885930bf6016c03b40959c960e1a03bc77d0c05018656a8ad310d207a2020c0350b8a008c64b84790bf601ba019c557017a137c2e28455021e004c64c829f0c4e01ac07d831f00820ce4019806103422402037c05b12a62ecc3e0405f8742429c85c837f206e162c34780cf07b1016e0118c970c0200d4008805b06e2234c64b80c30c2d016e01a8601002217140118c9700de11441198226809b008c2ff8c968097115464d85c5006a18ea023c67304e500f64eb882c806b008c6488035192e02246768c9912921154234803d151a2e2c2ab80bd09ce171413b8759008e06f4400804b0b62304c6078d3103460b64180847f18b22d64381804d19322a345c584e7037a)))) (q (q (ReplayFast.packedGroup 6 0xc24192893306621f54080856b0f0e2c940274185919610220c1c3191265060614688f9043608445e285330f1505fe3a587db02f7105c6484179801a183c6484177827e08cc2ce822510021b246484175993207ac1814173916e0e920b8c4e70b9a25b20b7cc9b0bfd0286050861682db1b0c0a6416b8dc60f2c64841578dc61a5c648414f9c96081c1858c90802f392c6488b330cb6005a0a6c86903d1052e434821280ab179402a888c82930a5415841458a360ac206fc0df0a35035e06b851a828719042ec40778f1a117c5cd4055975a0152010d021008a40fc1868021130a2ebc03b4021a04200820a0c06d057a412c82683d5207e294c50885a7165504de34d898514aa03240688289026b0adc63482188263053c14e412988c60dbc162412399360cfc19e835e80af07140e382e68043015c08e8020808b3f94022410fa14e043a02bd021193620e402b80219fca008208fc6430b8a11e208dc11b16e21cac4c4411b860e28fa08ac72b060d043e195833301920adc14480d10741042653689e314e2247a07fc455066103ee29988c30e3101de147807681ab433c06a40e78d36033c07340778d3e01da07ac79d130a295418d80d301a20eea078c357076103a61b7827481cf03244c282b714aa03441444007856607347ed800680b7046c090805a81bf098c1e2801481af15bc28685d281ab434c27a40d3a1a20a2a068d0d108c103367ed85508193436415140c783a60b02061c3db0581030609b8228817f2cd411440bb881a0f9205bc129191d02c640881f6811317ec044404d8a420132030c0611921005e1e080168013316400440a183722dba023cb89008d027616a81aa8137296404b81aa80132ec4004408988ce022204cc4a7092a00a405040958fba1f842d14059855e0164108408985920a62041c28d080d01fe64c894100fd01f62e4807480f700c42bf88b70fa901d62908453112501c63598863125101be3a887d680d72cc42424019a07e0064595406987520eac2cb405f882616b202cc7f11651015613389c8809b14c4222847a80971e445bf8ba100f501160b7902a806b2ecc3be81c080671d34503402d95b205b2011ca9d1921008641c834107aa2cbc304401584c60262006c00d193d004e14a84f0801b11544a98015001a004c01a8023192e17f4648860119322a3431a89e313be17ec558841f15c22472006c0210046325c0168131046600542f385f106fa047c2988b51001a020c192806b01a60f1c14b8285058602542cb85c48043004c0118c97002a17f42fd8601006a32445d58ab1016e1b6c36f86e308260c3c09a84570a6609140208021004600b464b80150bfa180401a8c91156202dc371830f026217ec00986db0dbe104c09a844502f22d42010cc99086e2a345178b87154e0c043fd8755037e1b1c42c86c90de2175460f8753071610742cb860d0b620752009c023192e005401a802d192200841538557010a13bc2e285e70be21804119813103fa004c2708c9908062a3418085970f3e08742b54021805a008c64b80150bfa180401a8c91156202dc371830f02621c0c2e285e70be208cc061829b0042008c7a3847d005a3adc7258207192e00542fe8601006a324455880b70dc60c3c122821f0a2613c452c81ab0bfe40841ed8e3b1fca171482f85fb21b208cc54683010b2e01c40268f0306a6017c815809b072e25640194021993200dc298893700661934155806b033205dc0b8802108420bb416f8256807b186c23f401592a60052009c013001a1714119813103fa03ec03582e68067047c117402182ee05d40b887c51205005600a8c990046325c016823306fa0084044800d044e029c1734021802a008c64b802d19320df401e80ab064a114413f8c911e8e08cc12d8eb71c96081c7818f0d157a11f428984f114b23f447ec8551043e150c2b08033026201045d58ab1015e00d437180b7189e03440108aa1005a008c64b82330262326401b864d033214c40ca80350cba24cc318823b100217040bd81b5120201d406680c70bed00868538531014e00a41cc90d903fa417c7f28fed023e2b6c78c85c5074e4084312868f0f3a38ec010902b019e261418a8839207e0e3481b403d804600b400a8c97046604c464c80370c9a05e418740339932325c09880330b8a0df409880ab08a20c942b98095034500ce29380891932325c09885c5046600dc326830f0a4e20ac0b8819709a100560118c97002a00d454689e508fe008c0168c9704660054098836f178a088c01581790c99005603e8fcf00463d1c23e802d1d6e392c1038513192e08cc12d84f114b23c0c7868abd1922011405780350dc600f481b8131043e150c7ec85510ac200cc0258ab1151a11fc4ef8bab0bca1714236867711961d5c133801503061f640cd81570c9a00e4257887304222b843b7404d91fe2e0c25484a100dd012e0578a8d20be029c1198013009a17140d1823f07aa02c486c8476808b00b40118c970262149c119825b00660c3c01a8a8d034602ec64b81310a4e15dc18782a7031605e42b584dc8067008c64b8033015e00d45468c910dc62a6c62c8c4f08fe2ac42c08f4708fa00b475b8e4b040e08cc12d821f0a2613c452c807d1f9e150c7f28a2b03a604c402a8f031e1a2af47ec809b008a2eac06885c508da2004420822d1196) (q (ReplayFast.packedGroup 6 0x740274053993e171422a81a308f20fac0e382a10131013e64f85c50346014c2548164807f003401f87db193e1df462c8c4f193225240058b930e9617341568b3b169601ec005803f009e00342e68b45168e1d2c64c877d0466327c62c8c4f18ce25245c9801d0b8e01f401f800b009e32643be8c9f00e2078203ecbb304f212c40b98533044a110c2f0834f02a6145416b82a90502071c1ca407b99360b3460a8a8d0276031412f829108aa113c15481ed0ba205cc5e085c509b501c63ed8b3b0b9a2d2c2a3404f801a1d2c3ed877d16b2105c648403f9932002c4a482ad0bfe32645c98c9b182a2a3447f8158807730841d140139e8e296478180128063232c13c401d8c02327a005c00b193205bc546894918d2319c64f81bd0b9611e4184837106de11fc27c400b82de3f3c82f800d1d923c642c6800b007631a46338f47073a2ecc00e87a30e9600c42c58115002a146c28888a514b228542a1803f00620e34648403fa17201fa018c01d074200343d1803b17663f3c764858d1e32002c6338f47073a31a4853905f206e01f481b801d001a1e8c01d8fcf1d92163478c800b18ce3d1c1ce8c59189e31a464c816f214e417c2ff9021007e3adc1378f030a0a0a54288872514b228542a1862501861e740188b630d8a099c2f28c908063163476487a304de14143928a15206e1d2c5d98c991f9e417c0388b33148604c481f82bd130a043c41c803100f62dfc4dc804e80fb42e42ff8f0320420a542788a590a8601f4006874b0efa1f6c20b8c9080fb3adc13785050e4a285431280c30f3a1a6c06482b70512034452a8985057a40fc0988a430c0e2cca027cb370c2100fe3a58bb312922a343be83e310be1734276817315be2cf459b8af90cea10a44b581f504be2a0c0af8260803b00347648f190076319c7a38c59189e31a40b7804f002a146c2888a5900fa42e41d08c9f08aa3f3c0068ec90b1a002c1ce85431932275c00a858b151a429c82f85ff1e0640843928a150c4a038c3ce869b01920adc14480d114aa261406781311486021475b860700fe3b6c76e801d016e1fb401f82350d4e116c0414085815212dc080407f8742429c2ff8f0320422ccc3128a4301c604c43ce80e6809f32642c08fcf001a3b242c68f19001600ec6338f47073a327c62c8c4f18d225240b78a8d214e417c81b85ff2042013c0068bb318d232644a4816f151a1d5c119807f0f321e343ca8b5316c6097c362847f04ce07d41128653028d01fe006860f1921013e85c845507423c0c14a84f114b2150c0278fcf1d92002c1ce854320be00d422582590f3a1a6c06482b70512034452a898500da189450a80150e49013e75b807f0f1a1e545a9825f08fe119438281e5076e1894063879d0d36032415b828901a229544c2806d2096413422588f114a61ed40278029010a3f9203fceb71f9e3d1c85c83a11e063b24005839d0a86327c2e28455176632642c0807f0742327c22a90b91f9e232c2d786690eb200c404582590f3a1a6c06482b70512034452a898500da02d43128433001e0c8c1978599064d01fe726856f0d621c9403f83b70c4a031c3ce869b01920adc14480d114aa26140368141024625b44068fe4828f32641a884cb096a19bc0a340838c42020c30c412380620dac22541159d92181c75b877d0fb6105c64841019c9609f205bc8070e1a251203fcf47142a3c0c392407d871a3242038cec90c0d013e12f902104de32644a4858d151a429c7e7905f1d922b0c0ba88ad11f223cc063894504161e7428285e50e4a393450a86b10fea2ccc0a08b2b1486261481f8aef080a043a01ec5e51392104a01dcc9902de2a34302894918ce2d7c5b68b55189e31645b28c9f08ba08cc09f8521007614841198c9f08ba31646278b5516da2d7c6338c99129218140b78a8d214e003401a817f015200f4353886313ae055c2ce8801038a01fc0388c0f082202dc0c88123051a04144e98823082900f67e7800d1d92163478c800b1e8e0e74781829509e229642a19037006a32642c08c9f12922a3482f844b02f242e41d085ff204209643ce869b009e04fc03a82e105b6088c291803c809f3f9405a806d130a2954069816705120e448678809107240fc59587f5142a0054392403b809e00ec4eb81571552203c2ce822510021cfc1bb83550d4e218c0388c21020100ee0278fe51f9e3d1c75b826f001a326400a85130a2229645158ec90b1a3c64005839d0b021a1c853905f206e3c0c3928a150fea10c4063879d00761d2c1d0807d001a183c648407da17217fc34d9021165640fc15e898514aa034c0b382890722433c4048839006205ea01dcc990b0214844a490a720be01f485c83a10bfe1a6c8108b2b207e0af44c28a5501a6059c1448391219e202441c844b11e21ed401d41018bfe28c40c8839f051a26e44db81d713a501f6006860f1921013e09f8233193e32644a48a8d001a07c42ff804f00fa045464885e51196272443d820b0c9a23cc5a0407d8bfe327c0f8845d1932252403e8863020227940c28c908203218c3538c9f001a07c422e8a8d02ee1b8c648858713921a642398801030607d203ec13f0466327c64c8a8d001a06045a08175065227941eb81c700f9013e290813f0466327c22e8c99151a00342a3816100ea171427182e105b62f141f585230a66) (ReplayFast.packedGroup 6 0x32442f2800b06fa429c119858d2042004c7a38c9f20be0e8478182ff012e2964021803b067604a472584510d6200d478c8b331486033445680c30f3a0114853905f206e4084764826f0a0a146c04b82ff14b2010c2c686b11e322ccc52180cd115a030c3ce8c9b0bca232c5d687571c76011c72f8e5d02560394215806d130a043c41c903f02623f44307818d0071011e5d69037193617942c6902120be3b240038b2b207e0c344c2810f06821824152860f031a00e47e84045a1721a6c06481350512034452a898500da0af4825904d079e40fc5268b2b096638ec003403b9d9209bc282851b1e8e025c17f8a590086232c8108c9b20be0d4c0188953176619dc06190b90f3a1a6c06481350512034452a898500da0af4825904d207e294c022888f13fa290c000879908a20fbc78c859480731e54133825f09ad00d664f81bd0b9613e41b884788063183c5588076805b004c0188c9b192200b400682a7193e17142f280b30efa002c22a803b006a0074676848f092a126417481b102661dec36f8309060200e447a8427151100ee1538c9f0b8a2e1439e8c150bca115401a84e7092a24cc02b8217111a11ac45a4035970a232c3be8bb3106e286c45583928063003464888cb002600c400e80348063327c01881bd0b9611e41b8800b005a04a408b401ba0be038c067801a806b1df40304031801a326c64885e5008e00c464f8035001a004c64d8c9100d20e8422a90b91e8e3b2472580d709e2296478c90a70ade0514016858d204240dc15385c5010a013c50a8f030e4900d60068c9b008e32442f280890063324435d8aad13ae03f400488cb0efa00d45d9818d0cee00c433480f7067a082c48980e1146a07bc01d4089801a004c64d8c9100d20e8464f845521723d1c7648e4b01ae13c452c850d0ade087c78c90a71196002c016833b0efa170c2c6902120be40dc15385c51e061c9450a8043010a09643ce869b01920adc14480d114aa261403688ad019a290c01885af166620dc272897b014502163be904b209a05c45298a4d176620dc409841680d3179446580470efa2eb43ab885f007a2724020833500d2105c4c4863704be067c04a826b0e6a1a9c4fc86af0c46307c383404f84d2417c021804e80d32eb43be85e5139225aa027c2590f3a1a6c06481350512034452a898500da013c31240618f66180a027c25d1fa100b6009800d0efa326c4a98bb31922232c0c680d901722ac433b8031125e056c4fe817d033a21a44ef81dd03b21f045308620804b2ecc0c685e501b207740a64019a06e408482f81550fea030c00c801b8f3a04da00cd0372042326c03682bd003210aa009cc9f08ba17fc64f801300160222009cc9f1936006c00989d70bf60034096859d038e002c09f8525038a0e6429c8337176600dc0d788c7046608940468aa904fe129424b84ab120601a42e28679004a20dc2c480910f9e2434592401b80c2326a009c013193e002c04440138bfe327c2fd800b01320df400981bd01d602ac31f40138132002c28f813f006e06bc4fa8103193e17ec0068bb304660df48108c9b1fca40dc0428fd101da417c00981ab009e42e41d0808b0c2e114429181c7001e089433f839906a61fd433c80250052030c56d8285095601b410690a7130a0a3c11a831b14aa034c15b828901aa202441c903f1656006c0168ac2809f254c006804e8133018464d408b859e03a2030c953001a1df45d9808b0dc6324403088cb0cee1abc4fe408b801a002c3be8047193e17ec5d9813f006e08cc2ce8225100207140e38337013219e433f890304fe022a04cc6d90fa21f743d787a90c66218c43284290dad02164a48085193617fa045c2d3193d021664f85fb08ba02140de8373151a11fc0754085810a002c64f85fb01e605440a983250131021664f845d0016003404283091922022c4f189df0ef61c9c12f8bb31595022e1be808b014e114419b827f05421872042c085193e2a342fd800b001a324433b8ab111962ecc1168b6d03a209444b486a7089a03c40ce8302810b327c22e8a8d0bf602140de83730c6a324204ccc9f025211742fd85c501e6054c1f54085801a02144f189df193e002c0b5808b0e4e32440a68bb31595022e22e851f0bf60df44fa813f0b3a071c1cc8029094a0b62042ca8d0c6a3242041cc9f0b8a16c407f81a306de148a03ecc990e1e0642005c07d001a17fc64d800b13be278c1338bb319222b2c0a6407d993225242ff8c9b151a002c31a8c9080f74084312807b018603d203dd0210c4a1fd48108c9b00da0af4089844a80eb07fc1cd40718bf601d4132859c80d702fc060801f0f4625ea027cc91009e183c55887fd1735013e5d98c9111961b2433b810b04f6223a01fc14f0f462292009c00d1d92004a005c00b193e06f4633801d002200fc0538116807f327c0de823307de22ec09e8455064d002e64f8c671932002c5c18949007e08cc00e800d00e217fc64d813b00d6013c09c813d00a70c94029404f993e326c5c18a8d129223fc5a082cd0e960ab4326804f0fd20c241b78bc50a662ecc43d87cf0f2a265c148406b959201aa038c00b055a32645c18949007e00742ff8c9b059a305454688ff034a0c244ef825f04ce085c038813f0626014a038c5ff19363264546894900162e0c47f8c15034a00fc1848b410466))) (q (ReplayFast.packedGroup 6 0x3c4b384bd0699005600080af0016005464c85bd0f3208cc112879519361e3412f8bb3192209ec33b8ab104a2099c0ce817d07fd005600080af193e002c38281c7038a08cc3cc82250efa2ecc01b80bb06ea10f4648867701b20aa42e2841b034624dc32684550b66124c41b81b28017327c0008369001600342ff8015193200044a98bb31922063433b80b9045a2ac40e886d702b606740be886914e60ffa00ac8cb1921002e64f800b08aa0004246400b800202bc4a98c9f001a2ecc11981c5038e0dd417e8c91119619dc05c86d700ba05f40054007993e00345d98233000202bc0de80eb19221c1407d8953000e2ac453c8022802720044448b90802319dc64840018bfe000464d85671921002e33b8bb31196057436b87350d5e154c15f4001800217fa003cc9f037a1c141fc88bb00f20e12000c0071936000464882ad0d762ab44658677098e0112000c0071922000400e8c9b0bca0ab40a6800d005a004c0038c910002004400e8c9b0bca02cc1568c150016041c4ef87b915a623dc00b89650622109c5258445193e17142f88ced003a232c01b823307f617e447281e717662ac433b85710aa600543268ad90f9e1d2c42680dc802b2ecc55886770ae2154c115864d112e2b64049824f00a208343e782530eb206dc065809e8023000400e8007193632442f282ad02d9003e3cc8b9504cd00060168007001a0ab46488c9b0bca003c00c86771196002c00886e312560054133800106fa1142008c00b193600b4003800d055a324400c8011001d005615388cb0b5e213400a4011854e327c00a81290069003e0068ec9005a3adc72586b10ade004c64d8007192219dc5588bb30bca02cc4658c150b1a3d1c64f8e3b00422854007803f00223c6400f801b0f320282010c00d1d92392c2b7814501ae00b475b8c910d62004c0038e3b00d63d1c52c809d01b20aa464d85e5016608b405c8019217219dc5588bb3119640dc1568c15001600dc119902120be0d4c061802500361e643ca825f08de19344a28ad90f9e1d2c3f383511fa23c0c0e6902106a60e8401040258466326c2f4816b0f320fbc00a401f8bd205ac382401b80461b5c537890a802b327c2e2823306fa115400a82170daa126c255802709b500663618054802f2e0c1668964802b014c64f40079e0600340168233001600dc64880151936011c1be8039193e04a42288007003e17942988017003a17c42f3803a802f3d1c0068ec90026326c648801501be00b475b826f0c0e0c7417f8a59012e002c1be80390742327c22a90b913ae011c19d80070f46201c2258edb1dba019c853858d204200c400b8f19001e04040218a43019a22b400d81311fa22a340c88bb3031a23cc0a540159e0600b464880150b1a3d1c50a80071db63b740338eb71c9638ec0974017864e004409e8616802b3c0c01283a119360034003801f19221794016800b0a620df485380370466004c7a38c9f002e00c400e85f10bce00540948451007500567648295002a0bfc04d8a590031005e0068ec902920a5401283a1217240dc64d80070f46201c225800b005a429c75b858d2042004c7a3905f1e3213c452c8269008609643ce869b019204d414480d114aa26140368353067622b472580cd0d62290c71d80168063327c0de84550c7e00440558034804b326c016800b0a6232440038edb001a1e8c1be8c9f0bca00c40948451001a1d5c5d685e5119608cc4a9860f031a00943cc879504ce2d8c12f801d07de0fe40cf880100b1001e0168eb704de3d1c0068ec90a0a181c0038f030285001e006802d193600cc0058233006e324402385e5119614c41be8c9f007204a42288007003a17c42f3803b0206225c3cc8162800f326c016800b06fa324401980390742327c006801313ae011c094845121723d1c7648eb704de14140a2851b0c0e02fc52c826900860cec71d8aad0b16232c853858d2042417c01a8f031c963c64599807f14863f440668a8d0a5222b400d8b2b000e397c72e8bb3031a19dc0a58711122623cc0c8844116c60742023c6bb155a232c06c8bb3031a19dc489804590d2176a01ccaad13ae179400688cb0026327c00585dd071a016c0948451006a00741908413007204344ad891711d60c4450282148073104c61a8757175a099c0fa87930236167a019c00d1d9200b475b80331e0609bc2828f470c0e050a019cf03193e17141d084550072179c2f8801d001a3b240168eb704de141428d8c9b19221794005853106fa429c01b82330b1a004c7a382ff012e29640218019067604a41538e4b08a200cc005802d06fa327c0068013214e324401c801d07423d1c7648eb704de141428d82ff14b2025c02180190252114464d8531004900ce85c80331e32044401dc953176606340f486df145e0c4421385f90352036c19180bc80671ac413785050a36025c17f8a59008640dc8108c9b20be2ccc52180cd115a030c3ce869b019204d414480d114aa261403682bd209641341e7903f149a12cc5958e3b000d00960068757175a1794465800b006e08cc4a9860f031a19dc3cc879504ce1f3c5a884130622097c0cf863d0fe22b6401984271416281439a86af1571006681b8c9b0bca417c7f28031004a254c5d98ab121722dec49784390032046403d4039a06e0034764802d1d6e09bc282851b1936) (q (ReplayFast.packedGroup 5 0x2c5d680050002001c633800f0eae1f5403a843b193e02bc1de803d00be02c402682dd027e117429d8517020a2a842a68169035a267a008c00b0012326c00680010006003c30f800519221e443ae8949175a319c02086e104e200f42db8b07114226f437b835a801f327c000800709fe3262005c0030012326c0028c9f000e000400587f9001e29a452d8a7313ae278c4ef832d09fe10ec15385c519320ebc1dc83dd08aa047c17287f9193632442ef80ef002e08444f688f9149a049a007c003001a00240028c9f000e000414984550022012c0078009193600040038c9f000600441fb8c90801f10ec15385c5001e018c1d783b907ba190c648894918ce326c3c886e1002a2c1c1df85b700922acc2e7401189fe3262005cc9f037a002c22a83728017002464d8c9f0006319c0038233000202bc27d800b19221b845588b0680173264032800a8013001c0008c9f00121cb41654009800221b400340058006230c6484003993e00440de8001000e1cb44368c9b015e000c006875706d203e415a880109fe326421d8071054e17140d185b1000a232c6484005800a21ac1d783dd0aea0eb44518b1708820424024879304ce17946484005993606f440089d7186a0d2c39f86b907cd000e00080af000e327c1b480110e5a21b464d84ff193210ec1198071054e11542e2800900c621ac1d783dd0026190c002877d0f321e543c6825f034616c4024800308b602f440580a5005e083424e8080800b32440088c9f001a17140008369000e10ec1538009075e0f74009864310d6018c22a80af0e5a03e420782b510da326c0de81c7100200540d185b30b62005c1088005149a0f7c1f0808f010d005e64d82af10520dec3ac828d005210ca00ac0030cd6116c5d987cc8027232c6484009993e0004057800706d2004439680f9056a21b464d84ff1932275c004873f034616c41f38013192200040578007193e0da4008872d01f20ad44368c9b09fe32644a486bb0bca2ab413388f30249004e6488007193e000427f8c9900221cb443680af06d203e415a800d00121cfc64d89d7034616c41f389490d7617943358aad024a1d8c2eb88f300de21ca004c007193e00040578011037a0024396886d1936275c22a836901f20ad40e3880109fe32644a482330a66089445b8d4105d604f441f828d060628ec5128a2710aa218403e808316fe2e1c1824011993e0004007c4550919002e64c8419006e0b1c21f400792a600340038791176602b2003cc9f00020da464f8001015e00340058705038e001c1198799044a004c3be8bb3002a047409088610e961c5c00881cf0f9e2b64326802b0a46) (ReplayFast.packedGroup 1 0x6498c8f000201cc64840018002000c2fe8c9e8007000464f83691922002464d801113be278c00680030f22))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40800080080000080800010000000000000a0008000000010200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40800080080000080800010000000000000a0008000000010200040000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40800080080000080800010000000000000a0008000000010200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 52, 87, 101, 103, 156, 175, 183, 207, 219, 235, 242] 0x40800080080000080800010000000000000a0008000000010200040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j5.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
