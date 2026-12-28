import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xeadce252))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x10ea1b)) (.fork (leaf 0x14227c4e821) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1be35c4f85f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x138840))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x11a804)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ee3646b897)) (.fork (leaf 0xfa1d42a835) (leaf 0x105e04262))) (.fork (.fork (leaf 0x10c145) (leaf 0x1622bc1882f)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1d239c54869)) (.fork (leaf 0x1422644a889) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x123816)) (leaf 0x1f62ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1ae35469893)) (.fork (leaf 0x1021c437831) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x11620c05803)) (.fork (leaf 0x1ca2b452825) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16a2644a893) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xc4581300)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1be3746d85b)) (.fork (leaf 0x1021f43683d) (leaf 0x110619430))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17a2744a81d) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdfdb836e)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 13 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x10616d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x4e01c)) (.fork (leaf 0x14e29451883) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ea394718a5)) (.fork (leaf 0x1a224447889) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xbcd722e2)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b235c6a859)) (.fork (leaf 0x108177) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xd214424809) (leaf 0xee1cc33863)) (.fork (leaf 0x1622bc5388f) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1e23bc738af)) (.fork (leaf 0x1b627c4d893) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x12589a)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ea3646a855)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1722a452889) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16e27c4c897) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xcbd9031e)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x19226444809) (leaf 0x115623444))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1da394668c5)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1be27c4d88f) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x128820)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 3 5 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19a32c6288d)) (.fork (leaf 0xe21b43582d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2023e460881)) (.fork (leaf 0x1822844e899) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ce394718c3)) (.fork (leaf 0x15e27c4888f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb7d68236)) (leaf 0x1722d459835)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xee1cc33837) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x104147) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x124818)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b635c69893)) (.fork (leaf 0xee1cc31833) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x10ca17) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee39c71867)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13065927a))) (.fork (.fork (leaf 0x10615d) (leaf 0xc7d8830e)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b634c6585b)) (.fork (leaf 0x18622c41803) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1622bc568ab)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x1660dc19823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x144858))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xe2dbe24e)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 2 2 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(prev h 6 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 89] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1c234466891)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x7506a)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1d239452865)) (.fork (leaf 0x13625449883) (leaf 0x128649276))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xc0d7a2f2)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1da3345688d)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17a2744d895) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xdd5b324a)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfa1d439835) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xda19416825)) (.fork (leaf 0x15e2b45588b) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x10218428821) (leaf 0x122814)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fa3746689d)) (.fork (leaf 0x15a2444688b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x1d239c728e3)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xe75c738c)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1da344668cb)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1822844f891) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023846c8a1)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xb5d64234)) (leaf 0x3643c85b0b416628849032)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1be35c63897)) (.fork (leaf 0xf21dc39867) (leaf 0x106e0640a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1722dc1c837)) (.fork (leaf 0x1da2f45688d) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1d239464869)) (.fork (leaf 0x1b22844c889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xd55a3246)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1b635469893)) (.fork (leaf 0xee1d439863) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x12222408809)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xc658523e)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1021fc3b83f) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1da394568a5)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe0dba372)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(inc h 1 5 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 6 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 13 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe1bc35867) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x104139) (leaf 0x6704e)) (.fork (leaf 0x1c629c51883) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x16228448889) (leaf 0x126645274))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x11d88a)) (leaf 0x1722d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023f44087d)) (.fork (leaf 0x1de2c45788f) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023c4778b1)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xdc5b124a)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21d439855) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xca15424845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1d22e454889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ae27c4b893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xcdd94242)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ba36c6685d)) (.fork (leaf 0x15623445883) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x1b235c6a8d3)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xe65c5388)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(filled h 38 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 15 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba3346288d)) (.fork (leaf 0xfa1b43582d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x5)) (.fork (leaf 0x1c22844e891) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e639c718c3)) (.fork (leaf 0x11018f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb9d6c236)) (leaf 0x16a2cc4a835)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd219c32863)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1da3946686d)) (.fork (leaf 0x1b62744d88b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xd8daa248)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e635c69853)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x7a0d40e815)) (.fork (leaf 0x1622a453889) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee39c53867)) (.fork (leaf 0x10e195) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xc9d8c240)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f636c4d85b)) (.fork (leaf 0x13224444809) (leaf 0x114621440))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x17a2ec5a8b3)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x14227c4d897) (leaf 0x148689510))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xe3dc024e)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 2 6 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1a233448851)) (.fork (leaf 0xde19c2782f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x2402803004003004)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1a625c49883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xc2d7e23c)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b235464859)) (.fork (leaf 0x102a03) (leaf 0x134838))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ea3545a895)) (.fork (leaf 0x15e29c4782f) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1e638c59873)) (.fork (leaf 0x1ba2844e895) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0xdedb624c)) (leaf 0x2023045c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1be3646b8c7)) (.fork (leaf 0xea1cc2a835) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x103145) (leaf 0xee19c1b827)) (.fork (leaf 0x1762bc558a3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13225c4a889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xce19431843) (leaf 0xd1d9c244)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19a2b44688b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb215429815) (leaf 0xb1d5c2b6)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x14227c4e899) (leaf 0x14685c))) (.fork (.fork (leaf 0xda1ac2582b) (leaf 0x1298a2)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 5 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(inc h 13 3 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 21] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b63346588b)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12a824))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1c22844f899) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x2023846f8a1)) (.fork (leaf 0x19a2744680d) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xb4d62234)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ee35c69897)) (.fork (leaf 0x1ea1d432855) (leaf 0x106605262))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xea1cc1a833)) (.fork (leaf 0x1da2f4588ad) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1b22644a889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe619431823) (leaf 0xd45a1246)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021c436851) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x14620c11803)) (.fork (leaf 0x16e2bc548a7) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d239c718c7)) (.fork (leaf 0x16a2744a893) (leaf 0x12d653278))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11f80e)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1f63746d8cb)) (.fork (leaf 0x1021fc3b86f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1f636c5d89b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17a2744681d) (leaf 0x145683286))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe05b9370)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 13 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21bc3584f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x5602c)) (.fork (leaf 0x1c629451883) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ca38c628a5)) (.fork (leaf 0x16224446889) (leaf 0x125643484))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xbdd742e6)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c23646b899)) (.fork (leaf 0x1021e43b859) (leaf 0x1338b6))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023c440871)) (.fork (leaf 0x1de2fc588af) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1de39c5786f)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xdbdb024a)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x130830))) (.fork (.fork (leaf 0xca12422843) (leaf 0x4207c0e81b)) (.fork (leaf 0x1722c454889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x121892)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x11e23445883) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ee39c6b8c7)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ee39c6b877)) (.fork (leaf 0x17e27c4b81f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xe5dc4250)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba3446688d)) (.fork (leaf 0xda1ac3282d) (leaf 0x12b826))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x2023c460881)) (.fork (leaf 0x1422744c821) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ce39471863)) (.fork (leaf 0x15e27c4780f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb8d6a236)) (leaf 0x1ea2d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1ee1dc39837) (leaf 0x10960b414))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xf61cc2d853)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b62744d893) (leaf 0x141852))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xd7da8248)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e635c698c3)) (.fork (leaf 0xf61cc31833) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ce38c53867)) (.fork (leaf 0x1aa2744a815) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x120810)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f636c6589b)) (.fork (leaf 0x18624c41803) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x17e2ec578ab)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ea3545a875)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xe35bf24e)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 2 4 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e234466891)) (.fork (leaf 0x1de1bc3584f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x2102202402803004)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ca31452865)) (.fork (leaf 0x1a625449883) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x11e80c)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1c23646a899)) (.fork (leaf 0x1f61ec3986b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x17a2d44e895)) (.fork (leaf 0x15e2ac4782f) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ea3cc59873)) (.fork (leaf 0x17a2744d81d) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x12681c)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xea1cc32835) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xea1941a825)) (.fork (leaf 0x1762b45588b) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x10d197) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xd0d9a244)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x15a2744688b) (leaf 0x1378be))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xb0d5a2b2)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xde1b43582b) (leaf 0xe7dc838e)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ba334658c5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023fc60881)) (.fork (leaf 0x14227c48821) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13e2444788b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xb6d66234)) (leaf 0x1722d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfe1dc39867) (leaf 0x10760740c))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xea1942a845)) (.fork (leaf 0x1da2f45682d) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e23b4728cd)) (.fork (leaf 0x13e2744d893) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xd5da4346)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61d439853) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x15222414809)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1de39c71867)) (.fork (leaf 0x16a2744c895) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xc758723e)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f637c6d85b)) (.fork (leaf 0x12622c41803) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe214427849) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1822c4578ad) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x146685286))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x12789e)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 1 7 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 6 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e2344668c9)) (.fork (leaf 0xde1ac3382f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x72064)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1a22c448889) (leaf 0x13b846))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xbfd782ee)) (leaf 0x17a2d452835)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f23646b899)) (.fork (leaf 0xfa1ec3585b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1de2c45782f) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023c4748d1)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xdcdb224a)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1d439865) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x14227c1081f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xced96242)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ba3546689d)) (.fork (leaf 0x19623c45883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1be36c6b8d3)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xe6dc638a)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 15 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xf15db256))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x7)) (.fork (leaf 0x1822844e821) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x14224447889) (leaf 0x13a844))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xbbd702de)) (leaf 0x17a2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x104177) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb212422809) (leaf 0xea1cc32863)) (.fork (leaf 0x1622bc5588f) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1762744d81b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xd9dac248)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b235462855)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xa611421803) (leaf 0x13a2540e815)) (.fork (leaf 0x1d22a453889) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16e2644b893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xcad8e240)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19224444809) (leaf 0x114e22442))) (.fork (.fork (leaf 0x104151) (leaf 0x1f63cc5d8b3)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x14227c4781f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xe45c124e)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 3 3 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ae354698c3)) (.fork (leaf 0x108a0f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xc357f2fc)) (leaf 0x1ee2e45b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b23544c859)) (.fork (leaf 0x1021f43a86d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1de2bc4782f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17a2844e81d) (leaf 0x143856))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xdf5b736c)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1be3646b897)) (.fork (leaf 0xf21d42a835) (leaf 0x1318b2))) (.fork (.fork (leaf 0x107145) (leaf 0xde1ac1782b)) (.fork (leaf 0x1762bc5582b) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1f23a473869)) (.fork (leaf 0x1722644b889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd619431843) (leaf 0xd259d338)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be36c6b85f)) (.fork (leaf 0x19a2744888d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xba15429845) (leaf 0xb2d5e2ba)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1822844f89d) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0xe9dcc252)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(prev h 13 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b6334658c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x110a1f)) (.fork (leaf 0x1822844f899) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x2023846f8d9)) (.fork (leaf 0x15a2744680d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xb4561234)) (leaf 0x1762dc59833)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ae34c63897)) (.fork (leaf 0xea1942a835) (leaf 0x105e04406))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x720dc1a833)) (.fork (leaf 0x17a2c45688d) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e23a472869)) (.fork (leaf 0x1722644a889) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe619431843) (leaf 0x123896)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1ae35469853)) (.fork (leaf 0x1021c436869) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1aa2644a893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xc4d82302)) (leaf 0x16e2cc53897)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f63746d8d3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ba2744a81d) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe05b924c)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 13 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x10a16d) (leaf 0x12c828))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x4f01e)) (.fork (leaf 0x16629451883) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ea39471865)) (.fork (leaf 0x14224446889) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xbd5732e4)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021e43b869) (leaf 0x133836))) (.fork (.fork (leaf 0xd216424809) (leaf 0xf61cc35863)) (.fork (leaf 0x1622bc5382f) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x17627c4d88b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xdb5af24a)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b23544a855)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d22a452889) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13466127c))) (.fork (.fork (leaf 0x10aa13) (leaf 0x121812)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1922a444809) (leaf 0x13683c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ea3946a8c5)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x13e25c4781f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x1288a0)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 3 6 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1da344668c5)) (.fork (leaf 0xfa1b435865) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x2023c470881)) (.fork (leaf 0x1c22844e899) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ce394718a3)) (.fork (leaf 0x15e27c4788b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb8569236)) (leaf 0x16a2cc52895)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1ee1dc39867) (leaf 0x10960b264))) (.fork (.fork (leaf 0x107147) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1762744d893) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x124898)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b635c69853)) (.fork (leaf 0xee1cc29833) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x13a2340e80d)) (.fork (leaf 0x16e2bc53827) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ce38c63867)) (.fork (leaf 0x1aa2d44e895) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xc8589310)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f636c6985b)) (.fork (leaf 0x14624c41803) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x17a2ec568ab)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1448d8))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xe2dbe37a)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 2 3 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c234466851)) (.fork (leaf 0xde1ac2782f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x79072)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ea3b472865)) (.fork (leaf 0x16625449883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xc157b2f4)) (leaf 0x16a2944a835)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c23646a8c9)) (.fork (leaf 0xf61cc3585b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1de2bc5588f) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f63d479873)) (.fork (leaf 0x1ba2744d895) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xee1a433827) (leaf 0xdd5b3364)) (leaf 0x17e2dc5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xea1cc32855) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x15a29416825)) (.fork (leaf 0x1762b4558a3) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1d239c72869)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x122894)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19a2444688b) (leaf 0x13783e))) (.fork (.fork (leaf 0x101153) (leaf 0x1ee3cc738e3)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xde1b435863) (leaf 0xe7dc8250)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a23346588d)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023fc70881)) (.fork (leaf 0x1c22844f891) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x202384688a1)) (.fork (leaf 0x10f18d) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xb6565234)) (leaf 0x10f1b3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xf21dc39837) (leaf 0x107607262))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x20230440841)) (.fork (leaf 0x17a2b44682d) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1d239454869)) (.fork (leaf 0x1b22e44c889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xd5da4246)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b635469853)) (.fork (leaf 0xea1cc31853) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1322240c809)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1de39c718c7)) (.fork (leaf 0x1aa25449815) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xc6d8623e)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1be36c6585b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1622bc568a9) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12781e)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 1 6 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 6 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1c2344668c9)) (.fork (leaf 0xde1ac3384f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x6a054)) (.fork (leaf 0x1c62cc51883) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1a228448889) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xbf57723a)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1ec3985b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622bc4782f) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023c4768d1)) (.fork (leaf 0x1b62ec4d893) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xdc5b1360)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf21d439835) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1422741081d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xce595242)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c23746689d)) (.fork (leaf 0x19623445883) (leaf 0x11762744c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ba36c6a8d3)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xe6dc6250)) (leaf 0x1ce35c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1da3746688d)) (.fork (leaf 0xfa1b43282d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x85)) (.fork (leaf 0x14227448821) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e639c718a3)) (.fork (leaf 0x12223c46889) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xba56d236)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa212422809) (leaf 0xda1ac32863)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1da3945686d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xd95ab248)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b235462895)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x9611421803) (leaf 0xba1540e815)) (.fork (leaf 0x1722a453889) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ce31c53867)) (.fork (leaf 0x13e2644b893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xca58d240)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x15224444809) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x17e2ec5b8b3)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1be2844f88f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xe3dc037e)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 2 7 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfe1bc2782f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x640a813024043084)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1a62cc49883) (leaf 0x13c848))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc357f23c)) (leaf 0x1722dc59897)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1f23646a899)) (.fork (leaf 0x104a07) (leaf 0x1348b8))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1be35c4f897)) (.fork (leaf 0x17e2bc4782f) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e634c59873)) (.fork (leaf 0x1422744681d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xdf5b724c)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ea1d439835) (leaf 0x131832))) (.fork (.fork (leaf 0x105145) (leaf 0xda1ac1682b)) (.fork (leaf 0x1762bc5588b) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1422644b889) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xd1d9c336)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x15a2744888d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xb255d2b8)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x14227c4e891) (leaf 0x1468dc))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xe95cb252)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 5 4 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 13 4 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a2334658c5)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x14227c4c821) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x2023846e8d9)) (.fork (leaf 0x19a2b44680d) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xb5563234)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1ea1d432835) (leaf 0x106e06262))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xee1cc1b833)) (.fork (leaf 0x17a2b45288d) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1f23a472869)) (.fork (leaf 0x1722844c889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xd4da2246)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1aa2744a893) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x11f88e)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1f63746d85b)) (.fork (leaf 0x1021fc3b85f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ba2744681d) (leaf 0x145683504))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xe0dba24c)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 13 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21bc3384f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x5b036)) (.fork (leaf 0x16629c51883) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ca38c52865)) (.fork (leaf 0x1a224446889) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x11d80a)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c23646b859)) (.fork (leaf 0x1021e43b839) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023e440879)) (.fork (leaf 0x17e2c45782f) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x2023c4778d1)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x142854))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdbdb035e)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ea3544a855)) (.fork (leaf 0xf21d439865) (leaf 0x1308b0))) (.fork (.fork (leaf 0xca15422843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d22c454889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x16e27c4b893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xcd593242)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ba36c6689d)) (.fork (leaf 0x13623445883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ba36c668cb)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1be27c4781f) (leaf 0x14585a))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xe65c5250)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1da3446688d)) (.fork (leaf 0x1da1b435865) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x20238460881)) (.fork (leaf 0x1822844e891) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1e639471863)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb956b236)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1dc33837) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xa212423809) (leaf 0x20238440861)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1da394668ad)) (.fork (leaf 0x1762744d88b) (leaf 0x1418d2))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xd85a9248)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1e635c69893)) (.fork (leaf 0xf61cc29833) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15229c52889) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1de39c63867)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x13e84c))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x120890)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f636c6585b)) (.fork (leaf 0x18628c41803) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1722dc5a8b3)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x148689288))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xe35bf37c)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 2 5 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 14 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1e234466851)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x16625c49883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x11e88c)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1f61ec3585b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1ba3544e895)) (.fork (leaf 0x1de2bc5582f) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17a2844e895) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x12689c)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b235c69897)) (.fork (leaf 0x1ea1d439865) (leaf 0x103e00260))) (.fork (.fork (leaf 0x102145) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762b45582b) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1e23a473869)) (.fork (leaf 0x110197) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xd159b244)) (leaf 0x17e2f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19a2744688b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xb215429845) (leaf 0xb155b2b4)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14d693524))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x129822)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1da334658c5)) (.fork (leaf 0xe21b435865) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x2023e470881)) (.fork (leaf 0x1c22844f821) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e639c728e3)) (.fork (leaf 0x15e2444788b) (leaf 0x139842))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x11b806)) (leaf 0x1722d459895)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xfe1dc39837) (leaf 0x1328b4))) (.fork (.fork (leaf 0x101147) (leaf 0xde19c27847)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e23b4728ad)) (.fork (leaf 0x17627c4e89b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xd65a5348)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xee1cc31853) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x19222424809)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1aa2744c895) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xc758730c)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f636c698cb)) (.fork (leaf 0x14622c41803) (leaf 0x13583a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1de39c578a7)) (.fork (leaf 0x1622bc56891) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x146685508))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xe25bd24e)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(prev h 6 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1a233464851)) (.fork (leaf 0x1de1bc35867) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x73066)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ea3a472865)) (.fork (leaf 0x12e25449883) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xc05792f0)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f23646b859)) (.fork (leaf 0xfe1ec3986b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023c4688b1)) (.fork (leaf 0x1422744d895) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdcdb2362)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfa1d439855) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x7a0d416825)) (.fork (leaf 0x1762bc568ab) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ae27c4b817) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xcf597242)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ba3546685d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1ee3cc6b8d3)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x2023e4748b9)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xe75c7250)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 4 5 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 15 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x10216d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x87)) (.fork (leaf 0x1c22844e821) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ea394718c5)) (.fork (leaf 0x16224447889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xbc5712e0)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b235c6a899)) (.fork (leaf 0x106a0b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd212422809) (leaf 0xde1ac33863)) (.fork (leaf 0x17e2c4578a7) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1da3345686d)) (.fork (leaf 0x17627c4d893) (leaf 0x13e675282))) (.fork (.fork (leaf 0xda19422825) (leaf 0x12581a)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ea3646a895)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xc611421803) (leaf 0xea1541a815)) (.fork (leaf 0x1622a452889) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ae2644b893) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xcb58f240)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15226444809) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ba354668c5)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xe45c1380)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 3 4 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021c43786d) (leaf 0x12e82c))) (.fork (.fork (leaf 0x10313d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13a2644a893) (leaf 0x12be50278))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xc3d802fe)) (leaf 0x1722dc59837)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1f637c6e8db)) (.fork (leaf 0x1021f43685d) (leaf 0x110619268))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x14227c4e89b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x13a2544681d) (leaf 0x144681286))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xdfdb824c)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b235c63897)) (.fork (leaf 0xfa1d432835) (leaf 0x105603262))) (.fork (.fork (leaf 0x109145) (leaf 0x1622b41882d)) (.fork (leaf 0x15a2ac4682d) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1d239c64869)) (.fork (leaf 0x1b22644b889) (leaf 0x140850))) (.fork (.fork (leaf 0xd619431823) (leaf 0xd2d9e33a)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19a2b44888d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xb355f2bc)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1c22844f89d) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0xea5cd252)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(bitC h 29 0 1 (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 13 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa84689426184c230ba1bec26118590dd61308c2a86e70984614437184c2309a132c26518410dbe1328c1e86db099460e436b84ca306a1b4c265183109a61348c0286cf09a4600436584d22ffa1aac26917f90d2e1348bfa8693002c5f9434185762e6a19ec2bb17310c9615d8b9686430aec5ca431f852e2de214ec29d16d10c7614e8b66853f0a7c5ad42e3853e2d6213ecb4b05c609f459e431b85c62ce2146ca1d051909ce50c827284e328641384135943204d2048ca1d0121010650c8040863310ac21a8a2f062b191c36343118d9618e434b430d8c12182c51f43098fb625bc49e43058fb625bc40042fd84861524424853c85f703b451142df9a5a1fac69742a19a1e0004688429b906220d451f429980f201c214aca250d2e2ab434a426b96e22dcc043c555010e28aa134cbf704a62fe2132cc15182e05363298655144e053451742619846095c61240e397c62f845da8a6b176d037e5e580df1799002e0058bdd17962f34095800b05460aec5ee80e317162e6c5d6800b05760a5c5ee80e317be2f0c5e28bb5176e2ea45cc82fb171104ae5cf8a691741038e5e68bcb1702298c5c1400b85fa038c15d8b9d05462e3c1508b7f053a2dbc095826504d209ac14a826100163b347658afe8017002c586426184c22c6a14ac299164909ae14a8b3284d309ac5a1426584ca2d4a095c29b16c1038e15d82a3052e0a7414f8bb117662e7c5d08b9b17162e345c08b8316f62da45ad80e304fa09a459d8b3d166e2cac0958b2881c72d2c5a28b4701c60b7a17ec2bb05460a5c5e38bc9176a2edc17b8bad17362e3417dcb7916e229745b942f7976e2ed45cf8a6717410b8e1718b27047e2ca2171c26916550b7e2ef8a2285772e4412a8b9285470a5c1508b7c852f0a8c15d829704fa09a45a68b4f168e2cec59e8b37165604a459442bb853e2d72151c29d16d50a86150829f05362d7a150c29d16d90a7e5aa800316ad0a765b1824316c90a6e132829716a109961358265168109ae14a826b16610a5614c829516450a6614c829b1d963b2457e429b80162c2a14cc26116310a5e132827d167d09961358265165d09ae14a826b16410a5614a82971d923b1c57d429780162c2214ac261162d09f61328269165909961358265163d09ae135827d1d8e3b1457c427d80162c1a135c261162909a61328b1d04d209ac7618ec115e909ae0058b0284d30984588426584ca09a47628ec315ed09a60058b0484cb2c4c130ca1d161d002e50c8b0080130024555800a84bf0024554800a84bb0024553800a84b70024552800a84b3002454b800a800f0024545800a800b0014527800684af0014526800684ab0014525800680070014524800680030004523800284a700045228002848700045218002847f00045208002847b287c50d8a3a8477287450c8a38846b286c50f8a368467286450e8a348463002c50b8008845f002c50a80088457002c50880088453002c5068008844f28240054225940e002a110ca05001508764f8800a842f27bc00541ff93d6002a0fdc9af001507e64d6800a83ef269c00541f19212002a0f7c907001507b63ff800683d31ff400341e78ff6001a0eac7f9000d07463fb800683971fd400341bf8fe2001a0dec7ef000d06ee3f6800683731f2c00141b78f8e000a0dac7c5000506ce3e1800283631f0400141af8f7e000a0d6c7bb001506ae3da800a834f19a400341998cce001a0cac665000d064e33080068323197c003418f8cba001a0c6c65b000d062e32c8006831318ac00141878c52000a0c2c6250005060e311800283031884001417f8b16001a0bec589000d05ee2c3800682f3161400341778b06001a0bac581000d05ce2bf800682e315f400341678af6001a0b2c579000d058e29c800282c314d4001415f8a66000a0aec52f00050566296800682af14ac00341558a52001a0a9c527000d05462928006829f148c003413f8a42001a09ec51f000d04ee28e80068267146c003413189da000a097c4eb000504ae2738002825313940014125800e138c0024123800e13840024121800e137c002411d800e13740024119800e136c0024117800e136400241158006135c00041138006135400041118006134c000410f8006134400041078006133c0004105800613340004103898e0022070c4c10011037625f800881b312f400440cb894e0022064c4a30011031e2228008818b110c00440c386e2002205fc36d001102ee1b58008816f0da400440b586ca0022052c2a10009028e14f800481430a74002409f8536001204ec2990009026e14b800481330a54002409784c2000204ac25f0001022e12e80008103096c000407f84b2000203dc153000901ce0a8800480df053c002406d822e0002035c115000101a6089800080cb0294002406381420012030c09f0009017e04d800480bb02640024057812a0012028c06f0001011e0358000807f01a4000403d80ca001201dc063000900de02f800480630174002402f805e0002016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x9401b80f301e2288c0768a61012103ce01a8a2501e628843c8816081e7009c0128037006a288451281b9144603cc3c8866f0f5a166c2364181916222ac11e41618cde163c3d4846c807318ec4a1402b944a00d45108037007600e4001802b004a009c11f818102c203c44cb8791082a12dc3378190896f23ec26a44a9831208d2160c2c1145111566358c80886f32e410a8cba849b1fa40d8c8951576223a078c0f1144505860c08a25006a288401b8039000600a40158025004e08fc4fe89970f220584337819082c3093421b8a251466265c51088e7096e10bc3d48901144e1e44220856d02c210bc0d883eb0a0628a20b0c4f702c2289425b84a91461058622a875309ca08f4269889302c208d431a4437849a2894510879111ce288c0798a270f6628945198997088210dc2758a2906c213f44018a2f103e1fa44f184e689d728a427e84ea886f289c4cb8a210b9a172c21b8595046a18d2284c66f0f05140e27e8a2e89d713dc5138a2f0ca2278c3a4815d0a0510de0d88a2906c2200c40f87cf035e139c11e8abd086d0936512899714421e4422088e7145209344808a3309fa1352126ca21144603cc126836106b619bc2cd84190f06057c0c184eb046913f651883870856110a26aca251442239c25b8791144a265c2178a2f09fa110451084d50bf208f428187cf1006207a282c8731455140e31a823489fb15a40b083ea89ef057c0c1823489db0dec20b44eb8362200c46d41b794620e1c2168442836306c40db881e89d3225455e889289cf1f3c0d8823d0aca222a272ca2102f605dc2e544e38c6a18b2200c4011461138651286a90d661a4a200c4011536101218cc4330631110e2008a30887f05940ba85f0883739ec12d8e7c87f705cc20d42e99c9639344bf898104790756511824701e506160798a22830328944cb8091004e009401b81b909b600ac01d8415145e28a416089a507f600d451088e7087e289401c8003047e1e4433784d50882110c0c88175085e08f432089fd030228cc0e2808f08f2077c0f9845f05d213720c0ca2b0a8e1f6440f8803046a06040c281d489bf08f43ec887289bb23ec1f544db94462984076444391ce153422143fb806a289401c83fa8123023c0dc803b003a0064015802500220034048408f811e15bc51144d99b4636e2266ce1104b2384a049ce9d099902460498090899f0e1c22c443d95261182162c753144d0a4e1bd845a81270b14049843d052512865148433058106e601a8a21094224040dc84cf144a1e443d4858f0cde11b2267ca33096a28c20eac4d303aa10ea23ec47d1d4d133623e8ea4897b25b44b58a3e837328940dc899688ef289435086af0d3106e60dc8a30884f0ddc24a41b9897a1284073856f144a00d451080390f52133c0dc866f032106e601c8035144212842b780e7097a13340018a2509aa05d411e81d509a6133c337869308ee110422a823f005228a4217802b084e28cc4498161037210ec21583870801135e2318a8508b110ee4b18a2e837306e421d44279442109c3d4856f01ce2894267866f0321109e510856f01ce133421784d7084d134626885f088ab115426784d883ab07540f4881c89b3289435086af0d25110e2a2844289af28842b784cd144a134c11e817509ab28843c8858f0b9d134e0dd81bd103913362d985b9099a134655985f2899f16c42db85f08323289434981910d2110be0bc842e899b16cc2dc85f0885f10bc11e44c9945210ac16144b7896e2882263c58d0a79131654687e304e5130631d823c897f28a421982c2897b12845128035144200e425bc8e70899128601a8039005200ac0018a23011e27f42508a31095328cc25a8a2111ce2894519899714421e4433784410d26064451483610b36173c0ba823d085e12a451987e707d62234429883b079a278c51584a7144d12a6517842b070e1002253c479038a117a217c42f03ce2072252c6f50c59128e23c845e894300d401c8419144912565198491082d11be4f1846e885f05e421744938cde1e7c36686c6890f1b343688a3e87ab392c1ea8e4c890b22b451f447d9d42097475143fb87f6288222ac455144511de51186a90d4a1152237c6510e9111b656e878288ab17ac55f85ec88a305fc11e444d94421e442c785cc8893192c11a43fb8f220fea162c2c5082a0a3614684478fd628ba222c17d0479110e51284410c6618e411a823d10061f3c40f4441944a1a44568868e887f00d401c8a251442021c20c443b830a08d221bc17d1125105e51981c5082d10be0e8823c884f224c577888c883707b411e441994421e441fd43b9877228aa20bc47508c1105651482c5151e0b02162c2c5145110463808a32881b0d6c160408f811e15c4513440788ba28ca1ffc7d3103d0fee51088e70b3617321fac88b037e22421f9c14b07810fc6327823487df1b9437583b687db1fa444543eb91262b9444843e993b628ca1f3c5d114410f861c383db892211621e7c8f511f228fa1e6c49513d2289a1dbc89b076d0efe47188dd147d0eee17582ed04650ee61d5886f076f227c11e43b58baa28821d9c6c9159e1b0a102ca27146611640238204875f03dc07c823a875b20f44208234875728ac43581d110dd0ea617382e504650e9e75f8ece85430a8468d43a5854234621ccc2a11a2d0e5e1508d148703) (ReplayFast.packedGroup 6 0xdd41cb82df1a710e5e2aa8d4686eb15346aa437386e60dd416f8d3686eb15546a243738a9a354a1b6c36d06e60b7c69a43738aaa350a1b6c54d1aa10dae1b5836d05be34ca1b6c5551a810dae2a68d4e85430a841b5857319fd0dae2ab8d0c86ab0e941aa857319f90d562ab8d0a86430e64190857319f50c862ab8d08863b0e5c18e857319f10c762ab8d0686370c6c1ba812b181a0db218dc53718710b8e171837306d60d5460542e38a6e30da135c3210a6a09ac18e82e3063615621c6c38d145e245229ece71086a39ca1b0c90114460d84514411b84a605a40a2811a8a5f090c2a1853c8a5b090c2a5853c89d71b2c2964071848601dc03844e5944a1b3c29744e3848602a4046807089ab094c2714141944e050427544c792d625b427284d481e728842c980f288c3090c263431186222892182c00506090f861f08a3285fb16ac37b82fc876b28842e78ab7076911765198461152a117226dc4db01e110fe21f8a22814f095405345e988c228ca22cc4591465118e2318a3287830f0451745e78ea2289a2f2c74d144d178e3a78a268bc31d2c51345df800e1ef22eec69914490c4e1898a2a8bb300043e645d584b626c22e9c95f145d17464b38a2e8b9b258451745cb84ba27ca2e4c0051001130e4b28a2e84bf097c26140d381a628822e2c5cd1441170e2e78a208b8321c451545bd90da28aa131c00104c516ee4378a2a8b73094c08d4317862e28aa2dbc2570cd516d61218070819b033451040d781ae2882067c0cf144103460688a2081ab03545104033847e00ca1e1c3c3145d0f2e1e58a2e87930f2451743c7878e28ba0adc25702b5019e0018066881310245184403880628c2202c405146116ce129862c840f081c51342098412289a105c20b144d0afe15f8a288817102c51845b18d2a28922d7c68f1449166634b8a248b2f1a4451242c7858e28a215ec2bd145103ae0758a2281d303a4511445b88b628ca2c6c5f11445162e121853c8aff17d451145078bd6288a265c5f314450f762f78a228013002426543d787ae0f7451e4365944a1b444c88694864b265c23d8938853f141c512412b86ca04ac5f58bed17c62f84071832502562fac0718be117c62fb43008bcd17a22eec14f8b9f0b3a2e82192ca2101fe288c5e58bd117760a7c5cf85a9174104ae2bf8325179a2f2c0958325179616342bf858b053e2ef45d183210a6a09ac18e82e30ab20c6c59a8a53166d16361928bcb0afe28845db8bbb0b160a7a095cbb5177604ac14f458b973e02bc5d045899ba206046e94587854e0ab4119458598ca1b4c63340ef81de288a18ac6cb0629062e1d9818b0d9e08f22c1c8b5117628fa2acc55916910c961928bd48a7714ec74b45818a763a522bfc32517ad09ae1358b748a6b14d45c2457d83c229d40f2457b99721d7c65d45799ba222846e94577811a15d647d8a228ae733d43d68cf28ae3331c6648cb9197632b45448ca48adf1d24513455b9442033c53280cc886b10d451444ef82960f2226bc89d113228fa1edc3db14650f1627c881e869315b42f5433d89ae28ca18fc6510d7d0bde13081e28587053c0ab881c85770c8c4508a2a8547145414bc2c3145109a61e28a2e84cb08fc27742618c82289206fca270c921d643a640db9092211411a40b99afe0b646c0400b8ab615bc1308265053a304c134833d063e002c14b82a305762fcc5f08bf5173e0bdc06d8ba1173e2f8c5f08b7116e602e42d78a2081b72de45c680df17422e7c5f18be117022e0c06d85d91445037e5cd8b8917322ebc5e180df17b10c7e18f8ba90692038c5df433d8692038c19e8bc317b6002c5fa456f8a6e30f22adcc4f187d0d9e29b8c3a853b0d9c2ad832517b60a7419e8bc48ab72fc41928bd517962f345f78be314da2f82192c29d17822efc17b829f84fa2e9214ec27d063e2eaa13ec3250ab615bc14e829f0ab209f22b7c26b16ed156e29a8b868ab315645118b470a2a2d122accb4500b62d1a2abcd01000e340a2aacd3b000a34f22a6cd49055e352a2a2ce0711fa381229fce691332399a29dce9308f63a4229cceaf04be3ac21a0ceb700123ae219ec31f175e0d0429a82a317150c7e19e853904d60c7a29cc535171109ae5b8826b144202145b94537944a30c433b8c3285bf28a46978d2d05be0a2c51745359702023c5c1453391ce1404401881e8a631f74439452f89f61a62296c6470d8906ee410882709fe06ec11e452b82b208f2294c93d15c624fa0c5c6bf03161b0a22fc45f1465149e51185a70a4b1ea42f545238d26289223dc9c308f628ca290ca230bde059c28fc5fb047914760e081c304650f4e2e98a2087a30f441e9823a8a370e541c982328a3328a416182c714ae24045114517905e20e411e42af94620abc514450b945621bc571887082cf288c2f781670bd5140e4358a2a87f722541fd888a89d7083c10544e7842208ea272c6170c3228fa26ac97112da25ac4b7823d0c22184c51f44b79c9625cc72644b5917222f411e4415945608f42a183b710e107c656288da835b06b40f88a3e83c7077c52c81e2837328c42048a910805016e02d8a2882c308f400283ae81e7151c2e6402b8dda1bac51f4025804a28cc01584b5146103b637f86fd006b200c11a4025806a28840128a2501231e440b040278ece1d8451f4025804e))) (q (ReplayFast.packedGroup 6 0x12c01280328ea335ac6b9474f9316262411e40ff97c603fc5f0474d8fb6209c0f489368e970d0c19d47498b42169411a472391c21c8a3a3c9df13d2118a2ffc1e7037a225209dc58d0276141a2fec5fd0bfe28fa2b3cab70a0901260128049006511862b384608e8b28944cb863f0881099e1338740839720840e5881e8e830a1c131460583ce06f444746038c0a180c51f473f8d96191436447118e22209a39dc2cf04751ce6248846486232894365863906222ac42ee4737881e28f239ac6cb04790b8e2b6888a84fb32e43b48cba81c709f407182e2874f0a7c28080ce84d70e9c14f826a8e63357c6b9472f9c96262c726403781a600dc067471b8e36289a396c3b703620fac3f38563047909a65178269151e0f22395c89f0ac622422bece2f1c8109d651587e1143209d210cc07d043215f238bc31f0ca21c5a394cc8f192d1c9e65c876d197512d66e884b51ba506362f1818d0add1c9628281790a051c8e3f081528e430a2444542ab85560a94119471f945e38f41ea86431c86394c374471d9a3a1f8c68f434d9bf20d346fd471b8aca22440bf85e28e3322540b9888a8e2f04f4363470b8eae1c2a388cab110491c3e5f18be10212043411d45b38b6608d2386c67714491c2e3ae8a3e8e1336d4383cdc91bbd1c16215840a85130a241314701876e22420a8c59702a21662377cac70a451bb671986eb9c86394a15dc2bb04751ba632c854508fa184c18d809306811b8e3ad823c8dc3325c65646dd90422b7c4114445944615b444883f5088a163236dc55110e91b6627c823489e713cc13246c1834e063c2f343dd8afe2aec1ee46bd8fbe054e40f8153104d137e51583b9076e154426f46bb876e08f43ec85c08d6f11e422d46b394561f7c4e985028d6314044cb881e8d5f15a42c5469d945608f41db85510b811a5e0ab81530b851a563c585088d2702c405982328d23081c53b82088d1f08d434482648d1b1f7449b468b937e28cc23d81c508bd1a2633d867904691a1651084c70c2213ec1da467f947e12f44c7893c8ce71e843d784bc8cdb059c1ee81570c2119ae34486870a5119a633a86730469199e27c82648ccb051c2dc4663945615244e9865e8cc319cc26a465f94561f7c2f8465d8b4e2884472854f0bf21e441f3465b9222244c11a46378faa176230aca250f1619dc3c1451d8466147408d461192de25c411e4087810e2882120c241049228f2305ca3308f2073422f44a7894e28ca304c7a7144d17d60e981cf04650e3e1c8838f046517ce2cf858a869b0d344778a2a85630ac415982328be328ac47085028bdf288406b8a5b01a117b67168e3e872f38846fe83968bd7375c6f445cf9b5a371a2b9cdad1b8115666c28d9a8aaf356c6b745559ab635d22a6c5570a99152e65f8cd28a7f32fc66c453986e232a229bcc93195112ee6498cae86c70d8c64044b9988a3172252cc4518ad0e061c0860b1bd50e061b586091bb10dae1b585f51b850dae1b585f31b5d0dae18e85f11b390c7618e85731b0d0c7616f85551ae10b7e16f831d06d60e0469242df85be357218ec4a5063a17bc67544a5893e17b466a449f893a17ac660449d86e2173c655437186e2156464a437186c6152c6414363869614dc636434b86960dc462c42998486004c1d4829886970da41a58c4684a319e448982530c9a18dc252413984a204e2022c251008909fe1b1827e80870d8c021427b893e09ea20fc4bb09390b7625d82dc852312ec14843678972107a13bc4b904ed04de25c813684fb09f41b342e384fa2f44171853f17d10da613e83690a722f4a29dc6110a75106e20d86148cb3184430a46579c92396232ace471cb1194e7248e568c87391c72b46419c4e38e231ece271c6d18c66fa83a48c5f37346f2462d9b9e378a315cdcd1bc518a66d18dba8c4f36946dc46259af63642311cd7d1b2118866be8d928c3f0dd46b342a199be0a8230ecce10541186e65b8cca8c3332d4665437d996e33321b7cc8b193d002e0058c7886cf2f441b4427d86ce09f45d3436797462ef21a0cea906810c6e7548eac825704ac630400b8256002c631429d86363122095c61906ce0df41b7812b053a304230cc31b1899185e18d8c4a86833aac1a0447d9d3e11f229dce8f0a751856746853a8b033a2c2c046139d12160220dce6508351846731841a8a8739842a145459cbe150a29ace5d0a690e9670183a4873338041cc44cd9bfe13342a28e0a899b133470b460b9baa18266df85f59b5617ce6cc85f19b0615ce6b6855585be35621bacd2b06e90dce694837286db349c1b6454d9a460daa16fc3810a9a155469082df1a6115562aa8d3e8a9b15346a642a199e20a821aaccef06a90c8667683208aaf33a418e43818bde0e042ab8ce70ae633da2abc5571a0917be66885ed997a17ae65385cf9922156663f854b98d214de62a83718696310a1b4cbe705c50d2e29f853706e20da46048be5069514de29b8c348a7f2f3c29ccba3177109ae59b826a874f2cd41354341874e0d0429c8eb486830d0475e43a7874e14fc29c8eb28a7f0d0475d441b883639e429f8e6e8837106c74145438a8639dc29f8e6c8a87106c74045358a6a39d429f8e6a8a6b106c73f43a5874a151470743a5899a386a1ccc3990a8a38321ccc4cd1c310e5e1cb85451c110e5e2668e1486eb) (q (ReplayFast.packedGroup 6 0x153c31e47e18fc20ee2336ca2b113619b2106c213041a28f2439ca29058e295c14b48719afe145c6c04439945210e402c82bc87e728bc21c83f28853339411c8ce2825710a4095886f18b504ae0958c7290df31946338a8118a521b631f87df10d724dc57889388d1b1844346823c90d3055411e48678c0e183411e48559506076a3cdc56d0fe91bee2b6813a86770cec1a2833f1479133e37886f90df6289c519849105c212cc26743f3945e12441f9475f94660ea435b4705870e1c12006c7ed001913b62768a328b3f167c2d18234814f28a402c835b057901862a3858a80bf222c574888c80af017c0308057014d1c766da8e531b92390c6ef88470fd51a662bc8dda8ce71e5c36686d1090b22942424515944a1b2c31d859880b7145402d8a228cdb1f742b3463d876e08f43f388948c3732e410f8cba86fb186c1be8cb9197632c46528a891945170e2e181750b8907fe49c81ff1279132e23d89bf0fed12c66bf88371b01125e0ab813f09950e5e51186730cd90d361a68396874b0e941cb436d874a12c2190c32106d910a60958c74872f10a431e4381885238d21bac4971bae37ba135c3970e3a09ac3af838086e70dcc38e83751ad119c61b98d64899b0dcc6b14497899a125a1cccdf3073117ce14f8698893327a424c8a268473289411c879b144116961588854871f00541c743798ce21692133c37904cd13be37b85490be50a66517849109dd00360068298909f0a9c42745a190a21682332c38b0cc916ee2dd8a2a898b131413a42718fc609c2137c7e3143209ba136c7e3143209b225cc6170971211639a8a248de71bcc42248659466146c22d485d8fbe274c43a4857870e28ba42ac2af11c2236a427c3890e81211e6f883988b9b21042b483ea871f0e3c3a04385945e25bc3f385cc87070e0c1c28232908b15243f8459d86b60cea057c0af0b3a2882414c7df0d6103be51180ef14aa03c2412c34d0961206e25b8a2e864f20244068a3c830b0c9c2bc8a2a80bb288c0778a570309015e02b805d03c109ce3f18272902f376c348c4971bda13321f3c65b0a5101964c18e4c80c71a44513406180c201940f0405f80be018c0f043d394420f9c55683d28e6b1b3c39a48138dfe1bf411a480f833208f2193cdd1064e374a080c021003e2f8c5f0870f020228843008a22901b35fc16b8d80901336046bf82d314510b5e16b8a288bd717ac1cb48079016360201ac8050069200651385650eda1ffe2f18acd0bc91ff65138ca30af61fee6568cc28eef289428087768ec728845db87628ddb10a437644e7841e139a1e4c2e108f2119204ec3c1013a0f223fcc6cb0c8a1b1a3fbca330922071422e47f5944e04ec0c6844488df11bc51347f3909a214411a47f190a215ac2c543d781f603f41eb83ae8e6f104c39b4571999215c46518cac8fdf184426144d189a2288a223c27d0e4e08f2145ca2111ce14042e1403d8516111a01dc03b007a03323f6c0a9015608ca3f5c4291c651f862a7823c8fa328bc21683c887c70f8c4b98a2e8f9f16b42d582348f9b020c04285f081d703a453280ea8ccb05a433247cb8a8e1f5c11a47c9813e0b4411d47c78f4e15ba3e2c0590941174651785d1159e1732043c04d09b5021604280868f871d3c001823a8f8324ec5648940823f047c10781e28f7f013407845d98fd21762105ca270416298410347bd80b2288a31bc8030c6d1eee11c81dc817f02fc0638a3c8b5323a44708312883328842808418815f02bc2d48a228f73209c0a981e7047916862d086ae8a3f17e428f407b83ba01ec0f047b781f603f451e4293946611cc14947b580c6017c0ed477d94661ed41ca877d0a351ed651984790bd2118c0e483a88efb0ea4305428b851628a23b1c0e306d203fc5e546e98f5a1e9410545bd88f20c4a2b3ca2b0ace16f229ec53d1c8a195c3be86e88e3f14f438f46318a7a1ba229dc53d0a750d361a68630872f1d8c1a683968a6b14f429a44cd869a133230bc75f0c2d153638e854c85bf1d7c38e826b05be35d21b6c71d06d9127e3af826b093e33621b9c71d06e5187e38e861e853b1d7c14e412b8ebe04aa29cc75f04d614e224ec75f04d612721b5c26b0e3a1d7c1b5431d84d61d7c38e831d1b351966135875f093e334a1b1c75f04d60d8a1a5c75f04d60d2a1b4c75f04d60da2071c75f04d6038a1b8c75f04d60dc4657436f80160dba320c53d0cb1106e29e841a8a8714f42a145458a7a151231ec7630c8112c63b1863c87330d341cc43a5869a37dc1d244978ec6388a214c7631c490d7624b842906ba092c25880088f67052c1054795886e331a272ca2509ca13ec36787948b7716f456f85ba8f47288c05680ee8f2f28942ee87959592148a3c7ca31086605ac221478d851622523c4c565111d18065f1860117c11e16130863f03c91df67298e55096e38f472047778f32165a3bace4b0e9e39323b9ce4b1c9a260c4c383ce8a1b09ac3af834b0b0a1152278c083010a140a068ca2101a2296406a42658a1a13c413247719ad6363c3b7cd731aae357a3b5cd8b1aae155a3b2c97307ca28ba3abc79101062882005c75f187e1d5c0054763946238741c68e1e8ebf30141308c068a7b14f4518434d9bf637e41a6875d91e628823abc29d02551aee35d8a2a8b4b169428986668ea70c0c17f80ce8097) (ReplayFast.packedGroup 6 0x9842f9464f8dfa244c3278660826b098409a45c98b9225122a6c8df128914e629c854c85f7288c3db82fb1479283651187b70f45282e51386ff0ad61e942374a09994a1c0c46f873399b6335c4808732810f288c07c8086940f073403b81dc89e7143c2794a0580ee138a4f3cbe317c2279c38747c7944e15b43e34a0388ea116a4f6cddf1b7a3722044c7a7027501d604480748cb319642a649bd9b7a26f24bbc3cd12ed17264f688de8aff36f46e24521876e18442e4823c893f08f400284e68643127c190447388e60ea44ac438388ea0e0c22d451f9446147c2bf85208e171c2c5134a019b9220946ef884713ef38ec5178e29096e1baa4f9c89f0b81274622a84ba92ff195c4e8454b824225fa1aac9d306a914e629c84370a9526e66d88dc91b8a26e24f8c5130d7d26e66ef8ddb108e26e24f7c56909a117263f387dd0b911c264ae8709108d258e6c5896293db27a466149c397c62f844e1870e93d7095c45949e98af632924eac9d50a99279e002886681d7091c07549dd8702390a4eac9b70a9527467298558939b251421b8cc28a7b377c6d888471b8a0e9440b853c9397336c48048ef9c9623bc72649c798de257a4e2cd8912c5270e12b88668abb157429749c1861a184245ec1c9039a08ca399c4cd0642189a359c7df11c21acc4e98733117a242a230c6ff08c126f66d386269377115464c49b9874a1a4438f49b788aa14da2c0cd7f1b0212c44198a3e8127160404949b39ac235ca4d8cdc5135f36244b18db0935b35fc1678d808ed71dac4b1443b8c2210ea4d5c889000a111a4a2cc9919461ff465689449353371440b49a799ae0c822dac455193232b203ac0750b691bae32187eb0dd615624a3ce4b128e39324d2c6cb0c7616c217dc24505f5267e2b183ea80bb1edc02e44ef8ad213ba4cecd570639264e35d8ab909bd097e1a2825e9317122c4c4c46b0bd110a62ab8428930b1f4c2ec498182661b124bfc117076e158c26e497d913e16ea4bdc0eb144517ae51982e1122d0dae1b585790bd525e609385b88bf713ec2fd83b492ef023c02f418b862a08f4288818a92eb1f9c0d849738a3e0ed23c4c89f0f11018637f806092df275c51f49678abe0faa4b2c3cd0c790c2e17f830b12b101862b5806092670edc2a7850a925f105411a415f82be08d23b5cd6b1ac235cc3b544618a8e1182495c7dd1255246e33687e091e7144c11a48899972087c65d457f957615fa35bca3305c21ada385c8f511121c2c2f248d58ada278c02f46138c26024a3cac8e510761642261c9310985119e5198467091617a22c8c59111f6236a313c92f1266189a38fc93311e514f649983810a7a1c7c46a426b925e246c3ca826a854324bc49982a08c6324cc29e450d8f2a246c2864559926618c2214c92f0ab10b7e3ca891b08520b7a24fc91b0f2a127a314c92f0c51136649784d88a73246c3ca8538893b246c3ca849c86d724bc3ca891b08520daa32cc91b0f2a19621b1c91b0f2a0d8a1a5c91b0695038e48d80e288ab1e5422a43718f2a246c1b8436f8f2a0dba005c7950016322c650447d926611f2049c9330125258e4978d9e92c31e54643495f8f2a32124aec92f1b4125665198463150e116a3acc58f0a3e175a371c7590dc50c763ca892f123635ac18e494b886e328a4a3c8ef04aa1d3a0c1ca2b0fbe060c11a80db02be197a0c1c183031224e2486c90d0d2925166628c8f0a6d14fe29f83208907049c241494388f60e743ef894092771f7c4854933926628bc74c89e51d3524ce74c84991d3524be6ca88531b2d1f16659857084471f14514421f8446087c11d479598f6071c63e4703944e32946588794838f1c0c0e38a26852728cc25982e1052524b63f58e42877f0efc282492b92de2502494c54b0a99171646d812f0b8907a60de81e90ba107b66478437192e1fea0dfc1bf03da1742491c91b14462f3407f834a911b223c576888c8237049c08d4763945210cc15482bc86d3246c1b4876292372e7c0578ba091bf326465688de923313346bb491788e60dec1498a8708c524563db84da921b1bd437b82348c0304b40ef436986d2038c3008bcc921728ac470850486f320141bc47cb9456159c3e5850a921305dc285490782d205ac1dd49058c22240e31d85288e3b28cc1c387f68aa70c846618cd686ab23942a98874864310a4190426b885209aa150c42906fa32cc1508cc70c3e336c312835509b213343158d77104a36343218da10e3a18c22a6c4290a99240621483548c3b10a430e48fd88520a8218ec429063923ce71d8a2f0702390c32b8631096e394a076c80501d91bb651088ed0a021712313cd5f1af223c43108da10c4e36d43158dc9104a377c32188470dda18c2478cd790ee11ca666385710af61ca2241c48303b923be1f1876504750e361c68a3091d7278c2b5805e918b231457888bc91bf10dc66148d59c5238ba3e1c7650f85203e0a8880f0b312346238825e918b217c42d8936917b217c42d893891771bc43d28ac50d2922e644f81651121221647d8884916b1ec43288754916735fc6c080b90e75228636486c700b610d415e48858e9208d440288da91071774440cab10b3121fe3c38793147d1f863f08a2a90f71b3436883ce8f870f8c3e1407380e60f2a43cc3b70c7a15941f548778ad2141a1dcca2b0772)))) (q (q (ReplayFast.packedGroup 6 0x26415788fb03e1026604c843305f925b614f881c90c307b461f8a688133238404c82af11f607c204cc099086627fc0d084428e6729a464d870303da1cca3d9caeb1092036c01a83c4813320ec04c46338cb60c9204cc099055e238447d81f08133026421982fd91f60e1c517854b06f62a8c1c685a70fc623844fa89fb0e12090c2e6856905fa146c0b584050b4218cc3e0885f0d5e071c37f87b3144d18ce4cb86110c6620c627f85f7027e20723d9c89b132e1f8c3e088df127a218417b863b082a083c10880030276298411d45a1913227ec4fa87a10efe12f42d0885f0f811c2647081f1100627ec4cb8a6f0cd218d429481ff12d6184427f881d02b220c443f869a872f27d41bd899711c20e1c517838d00b6016402a851b048629bc31a85290c2213fc40e8831072d18ce4b5896d1381141e4cb841d046e01ec09a81dc873f016c02c85068133169c04c82af11c223ec46d40998866026433b89ff0885068e0e481cd0b0d02660d188fb013227d44fd839e8c2b08e43c880ce873f15b44ff8433088630fc2058999199e396c3d38de70b4e27f43f188e111b635ac07686150f06323c11c87910f0e2edc1b48a69192e0e7c61f829d0256323c64d8d570af236f400589991d0e10dc0e28a751b4e18cc714870909220f345178e3b112212dc3d9439f94aa15b4219840b13321f8c23a839f140e297403f808b052e1d1c3958891031a290252ac7c9079a0cf4384808b039a29723e4c88b1122063401e84d7076e0a5c41b87c89483145c1db87c989fe20723d9c89d05431604150470994ea1f8c2f4833d08f611c4045890b04de135c13d825b08421072319c1c509da07d45204099834627f474387e30866289c6528437038a27fc4fa89fb14ea396c20589991b7a02643d98019003602e45358709133227f40e28a750fc613b423a848f08b6022c319827514aa09e43e4829114f91c267148c3f053a04ac00586190af2333c6d38de71aae18cc23e8d6b191e189464d84d9196218ac663882513961c223d9cdbd1332289c0e28a75194a3a1c27387b3145e152c53b470993ee13343844a7d851a12fa535ca6b144d02662198099013e0a5a53dc03d052d29de71d8a2f086e30fc14e812b001618642bc8ccf1b4e07146f387e31aae35ac23e8633191e326c6588cc7139613346bb862109b218ac5208e29096e189c41289a713ee07b44238a691bbe0da46e48bb712c21e442808d8d032221c2520c475073e078a319c8e10b4e1e2c520895d0dea18cc44e889b11321e0c2cc81510d3a1e843738a3e94d7052c5354a75861e0c0422d4a7384ee0bca538c63b126d1ece51384910f6529be470803511b529b604c809f0a311fee64b87fb134d29ae24883e1040a022c52e41a393fe10cc0d1844294d312e42c289c694cf1e9c1a4414782d207240a389788593026404f82c89337266c2054a638132027c15f4739841e1ce2530c099013e21ca52fc67708852976219878f14ae110a52dca210b361e4432e85fb0c21296609081250c76203c49b4a5782d208ca39cc12d03c513161468489091a0bea051c1c5145e0a641f987390146031403f8471098a107413d842094ab104c207839f041a078a01cc63d0c2200e2529ccc312011c266bb8708949b0da45264435886a28c2491ca21176e248a528cd8d0c51293e494857b1379293625c89c6800f1604003832694971f7c40f44c3924e130a524c8b304aa21c2523c56d112127a63b4823c8acf159c3f0421991660864193470b876e1b7c26b42a5854a1c2a2b3c7d90acd11fe22380031111097e23f825e92fb3a1c4ac847513ed0f260e283c88aa3274c2a848778a7e27a419046798f5219e4344859f10ed15462a8897c948b1c943dc85049487376c1cc4941931a25ac4a0427d84fa24a22cec0ad0b3927c63d489f09483238427788fb006a07c251dc6711aed28e60be84d08e1336343844a37838a0e5428d83bb1409280631589c5140127ae4f5887089c7074c27146db913e1b6a484c9090bc119ee3d2867b0a260c7a2d9c6890b6511ae238846a858b2af416246378cb618dc11a4a3593b60f342514a2d84ae145a4f9c54f13e526164888984940328245004a0f9ac2355c5074a1f83a60f824dfc7d70bb10d0623d89bf08b50c6e18d83408ffb1ff44d346d797c6219c5f046d58daa1b5c51f4a1d8976269a50dc6b71542128a50ccaa108b5285e4d387ca942b038c2524a139b1a2582508cdbd0ae50f6e1dd83da89470b8425143fb92e20fea29ecd771b1a18a4315853c939b11e404181e088d711ac3db49898912262229ecd7312c227146e4853c8977323c64b84bb13991d463a889c4941f15544b18d6b0aad1fde1bb84750fed0426084823a937b323c24e8929129619624aec8e1121623e655c85c09127227c44945938242045c3f040618b260182443ce4b0f8639323e5c3a913791d0626b87ca8e170bac3a0461d910e23e4385400d8026005400643738c3a0dca47ec8fd06e5187e30e861e88fb23f430f431b88fa0c6a314c95d0c5128264ae8db692c325746da412b82562582480ccdd1201257e638895e934b2824513447388e628ca482c9971afe360441c89050a2d17ee2fd8a20931726945124943931628ca48bc9171465237e4cc89428f7b28a41b088fb0f7a0b02382c70514610e3e008838e8be7) (q (ReplayFast.packedGroup 6 0xf342828503148a07c443e863b118a24dc51781a7031e1244021c5e10bca2b6c513404180ca392a01dcac513fa0cf41e6804f1446288441d84331336026466780ff176e2f3407186170256002c02c8d5711c2110c205878f14c205a433b8c3f14d2143464e8c9906fa32cc2b8847d139613341a780410fda299403f8873057a02dc063810301ba010c1a8826d050209ec0228421083a11c411b895908b6289c0e3856b0a5a00ea021c83b11c2236c4028d6b1cb6379c19e8e870fc629bc31a833f0c6a27ec4708d57079a15e46de8a210fc603b43278a2f014612244a289a7051e010c11b80cd053e20742cb8833106e21fc3bc81ff1392061c49b82170bcd010e0638a21083a28f4211822d008600ea020c83b088619dc5308d6b0816396c470833d079a266c6f38a210fc60d1443982bd016e031c08180dd0082355c19e83cd0af236f45108e870fc618d40698471046e256422d8a27128a071c32789a7051e0e9c18385970ef21c6a069ca21067a1074211827f04da0c3c0418959144e193c5178489147a1edc11680d2808329bc1a8826d04f6108420e8471046e256422d8a27038e15ac2ae852d04e100ee066803b053e01021a8c83b061e29d44ac81c7144e1fc42b5886311210d3e1b087bd057a031c03f8273046609ec0e6842108b611c420e4345807a01fc02f8233011e01c60e6807080fb01f406b433f944e256431980a2860f288406983a7075e20742d882570bfe14aa147cd5f1c7a35dc3108e29010601f46d386270a7a02e447742719442034c1d383af145a207206ec30701ba09b41a7827b06a102660278a2313fa0cf402c843305520d6c2ce899b05920c1c4748345067e265413682790522288c05687e3079a018c46587bd104e0b5c053807f0989018e41d8a23015a225402f889f011e03bc1d7825711ae1ee2027c9ff086627f404c8a21009e018c425808b0b1e1e442fd827101160dec15482ed14b909c632e88e508ea0dec3f1843311f61e54157840114ba102c33b81cd133217a41e68501103a06442ff823c80c711d41bd858f0f2227fc4ac845b144e068c3d387d0809f27fc4fe809907720a3c2308a27038a1f8c51088e5089a163c3c885fb0cba0c04425808b11f61f041c68387089e28bc4cb8861076e08f429084dd000a20bc047827100c609e42738291009e29f23e0c44d0866266c52e8443048619dc2e2847b0bd212441e68a2f0e5a21840c884f50cb517163368a590fc111864258a2108c21e9c2c7879111ca1f8c47d856d12060e341c38a2f14b6193c4f184dd07da1f0411a885f0b89240e3f188e5089a1e4421984430cee1e0c37e867e851f0ee4180884b01160264510858f0f2217ec3f1843305520bb44838997120612cc21983b9132e0bb415483011096022c14783b90966241c15484fc851f28bc4b2838d0a36125c02a8361051d25961548a5c9207289c0e28965071a0e1c227851b145e01544818361051d259625982a914b9240e43083b700aa289c15483eb011e158c031823d0a42083c1088005105e08ec025832d0941218631d897112790a3e5368763051a09c413b828e8773026451087e311ca11344ff83b8889b0abc35843b9889a026451381c5086627f44308a2f14b628842c787910bf6197447287e3107623ec1dc838d0f821a2c1e6863d0c76265c49e444d813210cc4fe844c912f15b41db87e713c6225a430c387067a12442268a268cff00d435843b98fc6266c19e8a7506820f3453883b8889b23ec41d8a2111ca163c3c885fb0fc61e9c2b68461089a1f8c1c3899b067a1f441e6849114ea0d0433f891a889b28bc52d83eb0c9e278c1db83ed0c7608d427a844d10be23143e0838d13351f463d7867708851ebe0e387828ea328bc1c385e90fa211c4062841c856f0adc6bf87508f4321fc291467f8c76290449b449793c6193c2b687a700be0fb401e859f014e15b409d89e30e56240a206c4370c2e04ac6478c9b1962331c4e584cd0016186423e8e5b0c4e269c0f68a69187d015e03e80568213396c3138861134d02663f18099096604241c68095070e0dec1ca8693145e265c41d88fb0a96295453587a70f421ebc51381c512ca0e1c517883b0a9623ec1bd899711c20e3415485a70866270426e889d113219fc31a863b006a0edc12184ff0a36207402a8839081a125a4b2c7230c221f04294868b0c762592535c099021202541c3837b072a2954517883b0a9623ec4cb838d0552169c2198a6b02120e1c517883b0a9623ec1bd8997071a026425987e311ae1c8c30887c10a521a2c31d83cd0e5929ae513856d13c6017c01e80a70276240e308890308892956154843305c20cbc1dd826f00aa09e41648291051a0af24e0c80306f6265c1c38a2f071a0aa4047856900e200d4334851b0c6a05ac02a893d0066184414f881d02b216c24cac03d0579099613282348cff19fc4ca867f139e24e2084c5a711f627042b687a7073e20ec04c84b3055227f43f1843311c2265c221890711ae0cf4391881f104e1ac41e6829f0bfe1cac02f823d007a095c05382bd097e16341948331013e0b6408480d09483063c0d385e0938323ec41d809909660aa44fe87e30866289c0e28a7511c2110c205890713320cf44ac83e1079a11ec23a8a2f0e56140c28288c50c76235c3dc42fd8ad2222a04cc83b11c2) (ReplayFast.packedGroup 6 0xa7409587910f162edc64783690e650c3e51388130f8d0b76510858f0f22064416e4307850a08ea180c58f176d07e63ef881f104e19ac34381f903fe28fa179c38f143e013a178c611127e24ac26042dd94421e444b9408d94460164123811b12f602342c342db932e21b216bc8e1132e09fc31b405789ce015c11d411b8382046a085c4e702160832169c1e303be021437642c992a6017a0cbc03d00bd019e0cb819f00cd00ae44c83b709fe00aa15ac6911362376a0acc79111da14044f98159103a148c0c88abb0c0a14aa0acc8ed0a022074291819102b218f2140c8550f7509fe40283c484f728f4106822d03c100ee01d89fd146509de01e83c684eb20d426b427190761b6a137c99b13a618fc435426d8b561bca10bc03d07e506a62cc86d3035106660a885990c7a06640ca86e709ae172c51f413991c220ec41381f106c21ef44ca87890a2d027e4cc840a8117137c1db88f881031bc43d38782809f05ac52b403b807611d41bd804f144601644fe87e30866022c15782a9034620ec47081f106c2020428089ff103e116c4cc840902d2161c0288047034203a2040c433009e288c02c808b055220ec15788e103e20d8453181a3010200ec23a837b13fa288404f80a913fe116c53a8138813f27fc04582a9055e20ec47081f106c2068c01d847506f6013c511805913fa116c10b804f1446288466780ff176e10cc02c808b055220ec15788e103e20d8453181a3010200ec23a837b179a27f474387e308b629d42f4827504f209dc148841f05e60bc4121804701d203c4123824f048a03dc07e80f9075e355c44480e30c2e04ac0798c9d194632c466389cb099a002c1be847d055220ec6b58d770c420f346d382af11c207c41b08de7034615e46de847506f610cc72d826d025a095c470883b055e10cc15a809f13321cdc4138153019620bc34e81e2813f10240cd8197013e126c1e883c7132e261432786d9103d09b66bf82bf051a0ef429e8d5f134e30fc286854c842f289c08d82470b0e056e02380e8811727fc045413985e229cc13a40bb9442288c17d87b701760342064c6e709ad027e06480cb02b5022e01d837b0866102c1d0403b80760c046d3884b011638a40278bcd01c6185c095800b144601644fe8e870fc610cc6de8579013e0abc1548de71aae09bc4cb88e104ee1c8c22681f11ad60bcc5108bb706c20bc407f8a6300a2011c66780f101d203cc07c83af048e32744448257144e328c1be83b7196211f44ae8729191e272c64b84cd195a30fc6bb8cc30a1a18844d3853709b21dc4494862b12c2283c4128dc91b62377c6e288471bb61fac3488e2f13fe396c31841038c6a165a06ec3871311027e01d83011096022c0278a2300b21f8c137899704ee0bcc04f87910a0223b440e89f301ba128428b863b0cde165a06ec84b132e14043c8836106b60bc42cd8533048629bc33486350b2d027e4ff804f1446016404f84a1144210cc04f87bd1afe23846ab804f1446333c5e680e30c2e04ac0058bb701fe03cc64e837d08fa00ec180808b04de09ec210827705e609e414889970af236f46d3884b1c5201644fe8e87065e379c17881f11ad6298425f8243039a00d4312828d1cb61c1426c8c3f0c5614344128c99196615c44e584cd1aee36344b08dc91bbe211c3f586311c5e1a446ed8dc51b620adc6af89a70a9a251465284910296193c3a8409f9442238401d8301011609bc13d842104ee0bcc140813904f20a44425804f14460164219809f020623840278a23199e00ec180808b04de09ec210827705e60a0409c89971aae15e46de8da7109638a45e680e313fa3a1c2198361065e0d5c0f88de705e2200c40280130486073401f8051046a03741c683870d6628bc71d84b70c9e289c652840c82070af4146838702060bc400981cd007e014402380f101fa03720aac23700f5040e1c382ed14b9037604f8a21132e1f8c20580c701ba107423882370a0e154413840f394d230fa069ca2300b20b5c16982fa819b396c2a2403b93fe00ea032c89b113e05442cc880f076e24dc37389cf09ad00ee0278a230fc600ec1c68387072a28bc03282af0346161c4cb824310762384226881f144213e45028a270bb2193c11a40b7879a1a2a051c64f00c208d204cc4fb076a05543cb40958d0a131c2a783d280cb00ec1c38a2f071a1f8c4cb886101321f8c4fe803b070e28bc0278a23107623846678395012a1fb45e680e300b23a1c219806500b210cc1ad82c904e609e4148828d0ec501966f38a6104e609e4140827b05220b7409c8421051a0af414b836106ae07c403285791b7a0e341c38a2f132e218471d839507ee031c05189971aae12dc71486350c9e24e41928a27194a274c0e285070106369c20640a3806a090c119804b05b620e428b83b712cd0196202816b0a36090c0e68a0500ca00d204cca210f2223b4280881d01e6166c33f85c30d2e01fe31a8309047901963278a2680771f8c01d806511c21132032c433133600ec3c887e311da14040328433009e288c4cd87e3007623b42808a61103a27f419e83cd0f22016404c859b1076110c205878f02d219dc2cb834f0322148c31a8a6f0bfe05641a8841480cb03cc299867f0cd218d42cb402b8056148a01dc9fd067a1f8c510809900760abc0d18a75068201164cb88e11076))) (q (ReplayFast.packedGroup 6 0x377c286884717c21fac3038e430eea25fa05dc9ff00aa379c4fa89fd14663a1c2bc8e29008a1e443c58787015228bc61f829d0256323c64d8bb706d229a464b8cb30ae2002c1be8433199e272c1b9878f088605a41d48da71c7a20ec6de8e5b13f602ec4ff805513fa28cc61f829d02561e2c6478c9b0f222edc1b48a69192e32cc2b8800b06fa10cc66789cb06e61dec3bc87870f1e01142218169075220ec72d8e87158a27ec4fa807501fe036456289fd146620ec3bc877b00ea01644ff84330f0e0d444fd89f50ada017c01e83f3107623843ef87c881b32f3428684bb134e19c46d38e3d1c5215e46de8de71ad635dc310877109b225843158dc9104a377c42387eb1c86195c2ac8e531c9639344c385810a7a355c6af40bb944e0a641f9878d09ae260c7268d57064902a661f829d0256323c64d8bb706d229a464b8cb30ae2002c1be8433199e272c1b9844302d21e3c71e8e5b11f61dcc5118bcd01fe143425d89a70ce2355c3e54075944615b410b404580aa27f44ff80d913ea01d44fd80bb14422b1402288e5012a10cc4ff8a5f01320d440548a23107627f4519833d079a04bc513895908f611e448d81210c760644178859909ea244c37386e50e8104be02a88e500b220ec219806101ce0d8446482bd007a0e8448889be81cf20ec43c81f10c76064409783e6817701d405489ff08660d4452f8a2300b220ec4fe8a3313f627d401d833d079a039c02a89fd146627fc19e83cd0152288c03a843306a2297c0228059158a02ec1b088bf11920af401e80d281770114327805513fe2b1401d883b02a60a2405d415394ba090c53740e7944e25645438a05048e11ec52e828901ce0d844bd808f00562232073c02b1129034e41d89850c9e20ec3ef827f02720b5c4098a590fe215ac42f888c80eb02a45e680e30c2e04ac005805513fe30fc5348c9d06fa333c02284b7144638a42bc8dbd1cb627f47438a331bce00ec3c8878b0ef21dec5108c8f192e32cc2b889cb06e601d471d80d3007627fc02a89fd0152288c02287790ef61e44510878b00ea10cc6678bcd01c6185c0958c3f14d232746478c97196615c44e58bb701fe143425d89a70ce2002c1be837314660cf41e6835100b238a42bc8dbd1cb63a1c5628de70c9e039c4648d6b1aee18843b886290c5620944fb88471bbe37244b08a091b4e11e44ac8ca30a6e1f7c507827d0271039e41d80bb051229741218a6e81a7289c4ac84791b4e355c19240bb907623ac537407594660cf41e68433088605a402c884f05e60ef452e87ed00e2023c2b7895b02a60d8415e404580aa27f44ff80d9007628bc427883b13fa2b144ff843314be0d443c7844302d2034c0738075007628bc42780a9144601544ff8433088605a43f689fd146629743c7835114be20ec4fd89f5067a22f41a0875f017623243ef804481cf28843c888e5013228cc45e83410ebe1f7c2e240d98fbe0abc51981a3067a116c1a084790089034e51983cd067902ee5198071011e00ac4484075807628bc42780a9144601544ff8433088605a43f689fd14660bcc52e878f08160d4402c8ac513f627d43c887870ef21dec19e88bd00e21224246845b00ea023c06c856f01ce061c0d9836111921ef406380bb01a60a7c36e41b3848620ec53740e79076237c07388bf119223d40fc40e7946601c4047856f029a1c6c0a987c304ed02a64fe8a3313fe0cf41e68055158a23ec4ff883b050202a4517854b0076039c0d6c83b0fbe29bc489870881cf090c2b4872114b902a602a89ff086620ec47d828108860d4452f89fd14662b1401d82f3144e1e9c2b6833d079a0fd444581b300aa20ec4ff89fd146623ec140833d079a00ec42788fb107627f451989ff0866297c1a8844305e6297451381ad0ada0164054888b00e200f407382bc8367288416e87910f2a13d43c181b310250a0615788e103e102de11c8280805722743ef8a590055018e36785b080ab01544fe8a3280ab0aa446b88c700c60e5405b890706720eec4cb805500660a7c52540b791ae0f4c4cb8063072a0e4c349837b070e28bc1c688d3118e233446b82a913fe10cc1a2835b069e1d2c35e87df10c20edc52284e9112a02dc513434591ae234c031838d070e28bc1bd88c7119a0aa44ff84331446152c24b8a270d7a0d121e9c3b914410a9643f85dc80c70aa44ff8ac511ae231c219835100c6297c51087910517288437685010516153c0c88523039621a2031c2a913fe27f446b88cd118e234c21983510816110c1e9806314ba241c056835b00b226540a9c33d12ee01c2031c90706b600ec1528a2f0552098c14182890fbe054c20f839d0802118c1e68062883f1f7c13f833d079a017c031872d0ad2107a210c89d0055107e32d8860881b22f4501440185520a941448a2f11aa289c23a895887a7288c15489ff0866110c483840b06a2297c46988c7119a235c4fe803b035a0bcc4ac8a2f073a152c1e2c47b0fbe054c23c861114e229120d6ca23158a27ec4fa89fd13fe289c3d3856d0b1a04ec19e83cd11221fd4222889d0ef618ec2cc86e703590ee64768828876b278c3c443a18f22278c051878909ea0644290823d105e088a1a8c99908150d3e01e80a6842f017c10b87f4868b184417885290d1618ec1e6833f876e25d411e42db93a60b6a192cca5144e) (q (ReplayFast.packedGroup 6 0x26247835f0011019e02a89ff0866110c3c7804513fa28cc0b483a906a201944fd89f51bce019c0548a27194a10dc0e2802b987e0a74095800b0c32369c6678a5f096e38a441d85791b7a3a1c5198d570fbe11f41378c8f193632c466389cb099a00ac23d85e9079a124471d8109016b038c1b48bcd02b22eda015c83b005624ea054c06713fe0154219835114be019456289e301520d8445f88c911f6288c02c82bd007a034a054c06500ce27fc02a843306a2297c56289fb13ea193c41d8a6f0dfe1fc42b583eb10be00aa033c04513fe10cc0338a2701520d8447d8a2300b2091c15e897b012e011c52e40a980aa10cc4ff8ccf0886019c51389fd146607143c7804502d20ea40328e5b158a27ec4fa8a27187e0a74095878b191e326c3c88bb706d229a464b8cb30ae2002c1be89cb06e61e1c6d384b71c5220ec2bc8dbd1d0e28cc6f38d5711c21f7c1928e3b092217a423d893b0cbe1c9426b81ad128205744a882c880cf01544ff8433088630fc14e812b0f16323c64d8791176e0da45348c97196615c4005837d199e272c1b9878f008a27f451981690752369c03284b71c5215e46de8e5b1d0e379c0338e3b015223ec5118bcd01fe143425d89a70ce2355c31340a980ce38ec032864f00aa27fc2198443187e0a74095878b191e326c3c88bb706d229a464b800b199e1dec3bc87870f1e01144fe8a3302d20ea46d383511c52396c7438ac513f627d44f184b7107615e46de8de71aae23843ef8a6f1ad615ac1f5839f0f92227421b82a080cf0194327877b0f0e27fc02a878f008a27f4519843306a220ec56289fb13ea019c1b088bf119223ec5118439007a025c1de83b5117a0f142f4406790761f7c53787f10ad623ac1f5895309ae217c4a04065808a015441d89fd146627fc5178065055e0a041dc836111f628845118059016a01546f38045107601941408d57055e0ee44cb88bf14962edc1b480f300ce38f451789fd1466068c3378ccf0f4a2b143c18d57055e0ee45db83690c2e04ac02a883b050223ec5e68a21144603fc0798c9d187e143464c8cb30ae2272c266800b06fa11f445f89970fbe209c13f86bd06c238a42bc8e5b13fa3a1c51989f51bce27fc37888130976269c054866504c216640fd86cd079e27240ff89d90e9a24dc0da8789101d02d651384910296091c4bd80470b0e073c33285e903b2082a054ca231aae0a9c15685870fda1f2c02380ef01f2251a033cbb706d2185c095800b193a0df451088fb144603fc14f8d6b179a38f471485791b7a396c4fe8e8713ea27fc11c878b0f0e323c3b98ccf187e325c23e850d196615c425d89cb134e133414786270ab60bfc6d3406593fe1e3c02289fd146610cc2218169075228bc1a88a5f10762b1405d89ff0f1e01144fe8a330866110c0b483a9145e102c1a88a5f107627ec4fa80a900ce02a44ff805513fa28cc517878f008a10cc221816906a2297c72d8e87158a27ec4fa80b5107623840f880ed0f061e9c5118bcd01fe0192033ca2709220a641f9814b038a031404b8285131217a452e847b08e2011c102820704920904273810b05a2019c14f8191084224ea05dca210f22239404c80bb11920ee205dc0c700aa20ec510806113fe10cc5628a5f0f220d4405d40c7944e124414c83f3029607142f4809708f6297433685931236171412182050e9e18ec0c887d70f5a14a427a84a90f0502ee5378501020502d6219844302d21e3c2058a3306c223ec3de8a23018e016421c8097050a297445e87ed008e00fc4c480ef01d20ebc3d6824f0f061edc23586f102a9019661f80e314d20ea46678e29107623843ef81f101da1e0c3ce80b50fbe20ec31f806512b902d605a850d176e018428081030cfd02d66ab8c3f053a04ac64e8c8f192e32cc2b889cb099a002c1be847d075238f42bc8de7016a355c61f829d0256327464c8cb30ae2272c266800b06fa11f43ef8da71076392c726872f130e1084097895d143902d625d8a16815327fc2198443081628bc02289fd146608e43c880bb079a02d405d89ff00aa379c4fa89fd14663a1c2bc8e29008a1e443c58787015230fc14e812b191e326c5db836914d2325c659857100160df42198ccf13960dcc3c7844302d20ea46d38e5b13f6276455e80d901fe054c4ff80551bce27d44fe8a331d0e15e471480450f221e2c3c380a90176276455e80d90ef22b141cf8c3f053a04ac6478c9b176e0da45348c97196615c4005837d0866333c4e583730f1e110c0b483a906a2396c4fd87870f2208e46d38e3d145e38a441d85791b7a379c6ab88e10fbe16042668d6b0c4635dc26c8d8d0c5625844128dc91bbe211c3f58e430cae15647298e4b1c9a260c1f283e310fe135c1d7850b09d2021401e899509920394419896d01ad054e5e6850d0976269c338812e816b289c14c83f3029607140628097050a26242f48a5d08e20144023803f040a081c0cf824109ce0b4401b80b5094104be2bc8dbd1bce355c2c08d5f1ad6188c29e40d98ef2015456289ff13fa28cc61f878b0f222edc2198ccf0f0e1e3c022844302d20ea46d38e5b1d0e27ec4fa8a23179604ec2c6829d0256323c64d836914d2325c659857100160df44e583731c7a38a42bc8dbd1bce355c2c084cd1ad6188c6bb853d09b236346af862b12c2269c4128dc90976) (ReplayFast.packedGroup 6 0x20ec033c9970fbe21845118ac50a9623ec38485cd0ad20edc2d0813a808f01544fe8a3300560e1c517864f072a0e3441d8047055e161c14089bf132e090c45f80670469011e4cb804680cf1f7c13f404780aa27f4519802b070e28bc4f1883b06f6193c1c68ac5086623843ef8861008e2324076803510f2157447584ff072e00f440e8839052d011e470883b027207c4022c0590ae900fe01e851880771ecc5224039907623ec537402b80aa20ec01c828111f6288c02c8361054e0ab401589fd146627fc206803f00aa27f44ff8a33007200ac15682a7081a20ec14088fb144601641b0843300762664204804f00a2011c0d080e8807719bc01d403f944e046c12380750b0d00ee022803b00aa27f451989ff0072068c01584750bd20f3415682a7081a20ec14088fb1446016445f8361055e2b144fd89f508660a2c046803f0de209b43c187ad12f6023c02380df0b0e013c210825312f222340a6803d0fd2187415f8235106e019a01fc03900aa27f4519883b050223ec5118ac5055e27fc0158045117e0a2c1b082ad054e103402c8433012a00e402a883b05022b141578045117e0a2c01f4095881205a402787ed008e0684074406789f21b7201fc03907f2015441d828111f60d84015808d13fe27f451980450076068c23a85e9079a0ab4153840d117e0abc562803f04a6049c4bc82d3029a019a01fc413081e28cc51184750346016415385870fda011c01f80f101d203f412782fb0196077c1d1406790761f7c4c286bd04fe209c40982350aba15ac30289e90bc900ee02a89fd13fe28cc01c81a3005611d42f482ad054e103441d828111f6288c02c88bf06c20abc562803b145e051c4c4848d0b0e090c028804701e203a40338a21051614041ff866880cf0914517843301ee03f407c83d10e6e10241d8819b025a0f1c14283ae808b27fc02a89fd146600e415682a7005610340d1883b050223ec5e680e30c2e04ac0058c3f14d232741be8d6b144622fc1b08d57055e15e46de8e5b1d0e27ec4fa8de704721e443c5878714422edc6478ccf01fe02342868c9708fa328c4a28537196615c448089a7099a357c6bb88f11ae61884314862b012a01145048dc91bbe211c1d280671b4e36c46e28ddb0d221c7c0a3858704861f7c4c2864f046a265c13f40959d0e28cc51781470ebe369c032812e80cf0ea41818482808b271450789ad017222244944039805610cc4ff89fd146611d401c836111f6288c02c82bd012a00e41b08ac5086627fc47d8a2300b20af401e87bd119201141a88a5f13f627d40338055007210cc4ff88fb1446016402287bd11ea23241a889fb13ea1e1c4f188e10fbe292c25e882702721a1c34188370c9216dc3b3887e80cf278c470883b0fbe2614327827f104e08d440988370ad61e0c033888c812b289c4ac8247012e297403ac05102b5019e3ce84d680730114015805513fa28cc23a89ff187e0a74095800b10762b14219840b1ad623846ab844302d2333c209878f06a2297c2bc8dbd1cb63a1c6f381f1100a019c5138ca5092a11cc20b8437038a250c6d383cd091e186423e80751aae30fc14e812b001610dc30c847d1b4e20ec2bc8dbd07461f7c04a87df107618fc4e985510cc6054432d8038812b323c1698c9b041e084465888b3198e18944e584d9099a18ac6bb8d8d12c237246ef8847074a1c7c3488ddb1b8a36c44e28d731abe269c0f680b514d101d66528a27053a04ac11c87910f1628845db8c8f0e720da464d821914d2189438181ed09b2272c4d3862b099a357c4788d7312c227144dc40678866015401589ff14be0d4420589fd146611d4022883b11c207c407689e31006201456289fb13ea0e8c3ef80a30c9e288453786f30fe215742b5852d07d6226442f80670f0e1de405b839f0f91019e3c184210f3a18ec0cc4045805627f45198475086627fc205878f007628bc022806706c223ec3de8a2300b210e404b8a5d117a014402385e9131203c4074848d0186091439b406793fe015421989fd005628bc24a8a2710762b144708a5f03e203b403389ff005601544fe8a2f092a289c41d88e103e203b4519803b158a08e43c8878b0ef228845138a2f08ea10cc221840b07460e6c5038a5d071e0a1c1e583c708a60f34244848d029a06740f180750bce0af410d83570e6d019e3d2878280cb20ec4e4889d12750116519838f081900ae33789ff00aa011401582ad054e20ec140836111f6019415783b9144222fc4cb8a4b0fbe27f45198a230866379c4fa89fb1cb6355c47a8bb7179a209c02c80ff06d203cc0d18ccf00ce02544ff8055158a00ac41d828106c223ec03282af130a0ee451088bf132e292c3ef827f13fa28cc51184331bce27d44fd8e5b1aae23d45db8bcd104e016407f836901e6068c667806710261e943c14095944e091c4bd80470b0e013c28e814504c206a2033c3690c2e04ac0058c9d06fa11f46b587df132e38a42bc8dbd1d0e1e2c3c38687191e12f461f8c97126e1434659857108f6272425d89cb0bd221fc2c089a7099a20dc3128d5f057e23c46b983bd0c522802015c067144200ac46483b8805701544ff84330886019c4fa8a210f2227ec562806511ca025452f80990f1e01144fe8a3302d20ea41a88de7005623943c8883b13c60184073402b944e329421b81c50055))))) (q (q (q (ReplayFast.packedGroup 6 0xaa427e44218ada23ec1fa426d91f609b220fc23d0dc615943aa441d84c2165a0c6ca270f4e15b40c642fd90a20bf220bca3309220a821edc3db14650a0e1418a24871308d401a838882b318ec0ac43dd87ba288a105c20b1ba5104e4cb863f0eed10363c5875709051026280859688030c444ef85e887ff048c08e812513c60cfa1f7c83f10860c4a064c3ef01910f7e3d484870d8d0f66512878b0e890f5e1eb83d907be1eda1fcc70d08850f9e31f834e87c72b4c2d741718bce05c42b743d3847a1cd409f86c4874f0d0c1d343cd89f2037a1e2ca250a021d121abc105006a0d5a1e0c2af06ad0efe367850f0d890ec628886cf076509de41a86df04ed0e860298a28873328c42c38442872f07140f141b38ada278c0d94391944615b447d87a70b4e16321c7c5890006091a1c5c31113be0a821c4c7f3031d0e0e1ca83ba86ff238452543718d220d8e5088ddc86bf12cc154815486af19d433343559466286422f434f944a19a42cb43478f4a14221a2c31113c613b451342ad94620ab43c74325801a28920e9ca310716110a0dbc907036d055617081548093012411941cf839e074c2c343218a1a2892189ca0314650c4624c89e5145d05ce0bf81730bc10c0e091812101fe1b5c51142fb886e1c9c51342f38b1e153c47685f905c714043c885d685bb08d4289868e85b304ac14e8c3e82db289433b816c85af266420e419f833e28aa01dc03b14550b4e2108a2483ab0754514414192fa28ca079c14101e50676083819c85a328ac47685668117022c515419786c6065a0f6c36303d90b2e1c18a328593297451842078cf2288a0c7c911040d011e0c7804680cf019c518428185520a0206ec0dd14650b165338a22828f0e440a342bb894628ca15bca1b14650a9649d8a2a854328cc21e845885331ffc513407985ce01e214bca27058a179a032c0651455046e1bf811a81870d8406141c383862812147c7f7146501864208060851721042774247848e3742067c29f019d0a260e3847b136a116a141c791043509f639a83b284ef26842ea426f809e06da136c9e305c5097e34c83988313095c2c440d381a628aa0afc18902bd093e51988bd0d6d034e23c81c51456020c189831700f6028402b4037944200dc0694249945e0f2c53c83c6814f00f405342479ba6061415d42459446144c2d18524814f28a41548433014d090e45485fc848328ac23c82e10625088e51287910cde139210dca250cde145203cc07909c508664ff840a842f266420142138b0e13f2039c073078100fe448803f111d082e45388af147d08260878105020e2212103c7d50bb10816514842b050e0af20fdc5791b5107e651384e70476078c037820a83db065c4d341df810a020c20c41d9801a28a20eac87305820134029823b050608ca0dac5c30e6906ce47d83ec835b003451441a9859608320d3c9971279068645d8a26833f135c1df419d8c9a16ca0cdc9ff13fa25620cccc970e0632cc394419786d2185c62d89c719320dc42e480f2830f0e2c1c4869282b72894337831082b314044cb869a82ab0d0c2ce41538dee162a0a8c47913fe27f42f4414b946611d41bb845a828b19f42214141893a21da09dcca50cb104e651284870cde04bc43f8880825f28943378487054904b651588490cc5042e1a3875c821323ec52341038b0a289207ecbb71442288c5e680ff137903ce1b4861718b6271c25284550976323c24e8321129614fa03aca23079a1244513856d00e903be01e83c081d713fc3cb40e78c36279a072c18d0e01037e4cb8a4a81b3151c37640d38e72015a065c413095a08dc12f40c7824e078a062c2d90e7502ee05d83ba81370b0404d82bc818700f415e40c1811e065a05dc0ab006502e647d8074816f136431540b58c6a244c49c40a9944e071424582130411028e4d0887e80cf004c00b8066813322f43af407582761112033c39514b9015627382d10419011e0d382c50d8100ae31a8034801b0034157805513fa28cc015837b077228840238a27072a161c1c38a2f071a20ec14083610aee0264033805901d5003602a883b0af236f403a8047144e10dc65289fd146600ac1bd8e29070e28bc1c68e5b1d0e379c4ff84331aae23843ef89971ad602645e680e30c2e04ac005861901520034667811709fe11f4482881d0c4a20e41118873187e29a464e8703139613346bb8d8d0c5218ac41289f7108e377c6e48a09056e357c4d380b503d9003602a89fd146600ac1c38a2f071a0dec4cb87df10c20edc0238a27086e329404c8bcd01c6185c095800b0c3223846ab883b00ea01640e284b71c5238ec1ca83931cb63a1c6f389ff08661fb407f8ccf08fa30fc05b8da708f2020c05188c910060fac047800d03aa146c02780f900660a7c06080b90abe057411e885d000a139c0f040b9932e2b1453786690c6a165c3bd864d09a902de0718617025629a464e87031396133441d85791b7a329451389a50c4e14344d38bb706aa07b205ac9d310d902a63ef8ac5144210641dc85470a9e232438440a3944e091c02c81c503e2209c1b087bd132a25ec26d82cf011e0ebc44683cd028102664cb87df10c2238441d8ac511f6152c38485cd0ad216841db82c31061025e3c5863f0b31025631d89710a51023624f82f680eb01544fe8a3300560dec1c38a2f071a) (q (ReplayFast.packedGroup 6 0x118c1de803509f216c441188730d96145a01dc9ff1462243c519803b038a129201dc90f146607144ff8a3108560e340e7840b145620ec4878045144a28cc248891315e217a423d839d1456238432f803b02ba00d20e7ca2b121e27fc5128a33092228c415781cf11c217020dbc7910a11059644e86d50e1505464a989511446054417e865a82a327fc5118151008a243c519891312220594248823f020a1d2451880390efa28aa0b2c56d144d05465188151055228a20b1ca25132e0f9a0a8c04502a2058c0ae890f14660e340b282e11456282c265865e82cb01140a88a31121e28cc259838d0ad6289c248833c82a328c40a8842b14510546518890f146612cc1c681650cb60544511823f036e28c40b28a25001a28a20dbca2b0872093a0b2ca290cb6054451181651462243c51984b3071a0fe44aa894d06b60b543d286bf067a016c0db42d5944e124419e415f82be28920dbc3bd057905965128a31121e28cc259838d13360fe44a9895512a2253442982e1036e0cbc51583bf05aa28ac1c68a31121e28cc25983f9008a25544a6887d1182142c0b2831f008a21f4515838d09960a9218fca270f4a0c5435f823d0a42016c41782c085ab1c6431e815f931604a427541518cb628c44878a33096625544a6838d02a2110c1fc815f120e27c20afca31121e28cc2598045071a15b45138491067905462158a28808b28940af8a3112a625544a8894d073e28ac02281c70b25011616a891112261f3c0af8a270b42254c4aa8951129a243c1c687a51466289c514856f102619d40a8805b008a0c7a0a8c3ab077a05421d5ca3308f20af41b0888b10a627fc1aa439f944e28a400687a50cde1c5c3fc85b2808b01141cf42d59222244c3e7815f144e254c4aa89510f4a265c1578043144e15bc4098675078213e4446817303a20b5411e813f027a208c49283e285ab18ec0ca85b083a307440f3882285030ea41f94097812e289202ac05505aa139a0d4c9cb094501560d4805482bf243c51989ff0b5612445148a310b5e20ec0af8281117e0ddc249415f921e28cc24889ff071a16ac2d785e908f60a8441d891112261f3c51485a1146225544a683f908160d4424e8a25073a057c4878a3313fe28a45128a310b560e342d0849d092216bc15085e906a20fe423d883b12a625544a8894d077e0eac3bc83150b650eae28a834f124a23841db850482bf196c2db8515075627d44fd88e102be1dfc297823d0fba0edc28245c1921e0e342f4847b12262bc41bb803a89270abc4878a3309220e342f4847b0542244c578803b14490eae51286cf13021e5a0afc4930d8e1e0c368815f0756142c2c1c5830e6916de3bc877b062a1b1c29786810d9e1a322d9c3b7111916be48781c5146516ae487841714550fce24881c507e50f163cc83c48b5312244db403b94561f7c4cb8a7100750f9e27c83e68b471f7c47088268b4328c42158a288b3f12a42db4597994626da2c9ca270f4a15ba013c89909ae009c37285b681c7038c4e3895f10de28522c7c53f18b6257c24d8c411429117e5128c3f0b0a29321b7c36f08bd151e29b854f06fa1c0c2a3458b9b1e25822bbcd8f141115d66c78628893319c424c45718ce235e2266c4cd0931159e2668d788ab333144804557998a269a16cc2d91935154616c8c9c80170b64005412b8256326a2a7c12b193914de095800a86430c8429b44b9864232621b4c369097115361b4861681c7038c25c42dd933210d420541b7952a06da109c2131461065e2cf82dc81e7065c079419d822a06721bbc3771465103611c840c86af041c1ab4407880e28ca17ec8fb05f9011e0238a2689d3226c3f284e8831f200c426818e86030c045e643e7944a1e2c1f3445f86fa117a2a3c9cb11f9117e22f88fc8a8b289c65284370c3114fe07186168a7b289c6528437088914b65138ca30af61112295c56d13c622d21f1c3e3144912760068a248277127409d452597c6183c5f0451d9106289228cc66f1449143e45c85c08a1b204440c81f08a0f071439c42298f3e08a209dca4f027513ee0b281770bc513d641188210fc616a2277c5cf0d310226511859f0111093641e824c89cb23ec0f844a5894a28ca271c56d11f6222a26fcac50f050d8e6d485cf06c50f7651185130f520f72263ca210a02170a262c7ef145d119642c8a3287e711e44ff838708c908c64b18d6b0aad08be041807a845728bc14383f2845308c4117822b04521b3443f85de87c70f8c2d844c193de288a25dc99701290d3e512810f020a265c27c834e895b0c444ed82a089531da410a8a268283396c5188a33038a3a1c1f089f706f6050220bca3313fe071420b8387146112961c38416894712646ab84cc89431dac6d840f581f2013407a42cd859a06a221cca2906b610e224fc7911449126e629858508e5117e0cc89ca836b06d4291440788be2a8c20341898312091a105c20b1ba10dde23a83770bd112663108d6b1aed125e325830e892b28c4219839889130da4252420186220802241c9e3083d11ce62d89c688c3333c4e5436584c20d92216c435085a19bc36144558f521422226ca2b10761412222ccb1198d0d2651187b1069110f61db899f047906fe51787e7037e07a4182443994520a1c21c4201829a08043e344098812289205cca230f4e15b405c44239462) (ReplayFast.packedGroup 6 0x157c2c44299944e15943ad82988773278c32887a5083d0dc6234848b080d0aee1e28a2483eb104c51241e98bce38a20e5c5cf06e106d62bf85c882bb07d46514159801a310206cc6cb02b100ae4ff89fd02ba036415b8a2b005505760158a2b13fa036415d83110d6e0e34512866f14421e442cd88e7144a265c5108501036a1f6c0f440d9944228943c88a3113fa239c2cd8419098e00ac51580d908f20e1c1aa82a110a60c444738a250f22265c280828304461104217823d0c6a072c269803502ba223a06cca2514421e4406c89fd145628c472d8da91b7a0ee451088e7144a1e442cd84c7145e28943c889970a020a0c3378223047a1e5c30884d30d461ab42e9843909590ee651784b71c7628844738a250f22166c2638de71aae2ed42a68c8f0bea04ac61f81df0332187c64b89970a02314c2c282830446110424485f910e216246b584cd1232294450985b31c520d1449385fa80572884512879100560ee206cc3b9005728944cb8a210a02036401584408bf728845128791132e140433785fa8c0330fc4ce81028bfb30fc08189bc8bf706fc0da434b89660dec4ac4151991e30fc0ef8c970696323c0a881028313054c0c445f9991e274409e45f582560df22f8c05b0d9113462b184d08bdb071c0e287c68b2b16a449440d99442165406c41e983d22072213c427146517ae50985390b7a054c44485528b53314c2d4455d902e29244d84559926608f206dc0db0ab904f6529813d0ab116a65128c3f0b0a16a2168c3b705a1175e71885d68bcf0f5440d45e58aa21c0a2b9c8fb1076225a0d9c84d036509963a4826486eb15cc1ba40c9944a03244c884d6810f288c05680868bbf37142af89ae8bbb038c61f45b38c561c1c41285b2819328941698639019214722e5ce2f0b950dd66ed83748bb317b472843818702194a2ebc3811c8917563f586528b971fac72245c99b9637822e2cdc90c5d170e6e48de08a6f14dc30c437d8a6e0df22dbce850c8116be74286128b5b3a1c320441b9d0e106a2b3ce870c2510ee4fe8a3288730e3421d4099813228ca0b2c89902c909be1378a30859b16bc515419d887228aa0b1c10502c501561668054822304440ce45458ace28ca1abc5ad06ad12e60ef84b889cb040c0f6439f89b218b2105c5890dca082a186c8e109c908ae512878b0c7e0d3c56289fd13fe19bc28e86a7145208ac0c7890c845728c40068a2b045622ec513422b946628c45178387094a0ab411541898abe0622162ca230b4e0b12005c00b0a890106020839f061a16da17ec2fd12511506020839f147d0aae2a085bd138604ea024c2ab0091170665d84a9197116f601180210739157e08b811910e11506091812510e1054e00c801b073904fe2af854102a504ce09f8133103916de7258e4d00821dd44c386028b67211c74386ea845708ac2fa45af91c21132272c83b09c916ae1188db087b728cc1c384b307b5089e113896e8b4336a45094591938a15da2c7c9eb0851082e10585888b1b28ec29c42d59abe0b5229ac9bb13a1082e373820a85ab15c416a40938126396c29a458b9226198221dc387087515be5138ca5086e27522b3c4b30bd5155638987150be114e63b7858a8a5b10dc3fd43e78b0a26ec1f344ef93421b1a1f3c585199e0f9c45d87fd194a32b4265c4370aa50f9e647815086c70d8c34841a1944a16146678c3f07ce068407e40eb944a265c28a873501d608f2249ca2101ee01f2231c3b1067d10e604185bc87f30ce46f342038a5a323c0cc41fd9abe159a02cc05b00b103a60fe820301d10f9e5108a2301fe2edc5e68ccf144a161461f80fd0a7222ec65243e38222041c32d819c879b289439a823d09fe0f8a1e1c0af0a11056e512878b02b50f063658a24877f35842aa436389de0d8a1deca2f07862a841e343ab944623ec2d387a70df50e9e0068a24873f392c4c38e4c873b22cc51443698b0a28544db42f99ba2091c17c820f0c010c7e629858e85fb040c4db42d58b1635ac6b942bf8e6a1b22043ca2306b6021a127c7a90cde062a124c8e70b21077e1b489c712be21bc24441cf8c0e16320afc083074d05464e885530aae04f621b8596826330fc071406d945e10ac12440458ac6224a01dca29008a00ec513813d00da28ac09882af11c20f34512413d8ad6196a02cc0590d7d04c60368a2b0076289c4ff8a31085601144aa894d071a0fe42058a25133200343d286bf0ad6196c098812906fd01b6036890f13fe0e3415083bd008a00ec5138a330ad6196c2b28a3108562544489891108f20d54512885302be247c48e8921006a13e44118a2509f21f3c33483e306ae04f402d898b02a1057e022803b144e243c519856b0cb627fc1c682a1047e1d7c51284f9132e11e41aa8853077a15940af89250fb61cd41f1415f808a00ec513856b0cb6289448889130f9e0d5c02d866909f2265c01a8565146210ac4878a3312a22534411813f02a218ec0af814710d5054628b823d057e0d842ff406d808a00ec513890f146605442b5865b047e15944ff8a310856244c1c6806d0efa22f423c81a3077a114c133826308161f8c5128999006a077c43584f909ea18ec28b887280db28944878a331462068c490891d123e11ec022803b144e243c51981510ad6196c11f856513fe28c42158913071a110c1fc806d0752))) (q (ReplayFast.packedGroup 6 0x289414585850aee15bc09d8be317c20404306810d135624a41b48ca30a0e0e7414589af1ad61cc217ec9af05fa0f121f8ca23144e15b426c8245089102564cb8094811b184404a808d0a5101fe25d8997107610e42a5807e861f289c4f183f1061d13665118a270ada091418743c187660f02269c2dd0435073e5118561039d133e51587910c761b2c34d87df0b8e16fc28144bd8c221cd411e86470b3d12060b98a271076159448441338d9e04cc1d943778622278c4ef8377145d0586047856502c21e8a228c085102a142a21cc3790711074e21581d2878f0ec4228852a840308041e3428b81c6314c2c2828a87b304ac0cc810308e5039e2e080e6827b323c29f812b063e06646298a25187e161450a813c83db14dc1be857b191e04aa0a8ca2301fe2f340a881ed0456314a066ca2b06860672049c55f019a16ac049434b810608dc24081e086270d1c51343058242048c168427186f60c4a128c4750695089e43885890b8907d649684d2812f284c4d7809682c738a439785de807300e451388bb144904fe2ac8a13077e15dc04bc439036a179a01cca3103ea089c0b186f5012e1be451185a70072151409f4163844e1be40e38097144628ac4ff87a9094a28bc0b141f5812e089c12889d30fbe23844fa8ad9107627ec3c081f50dea288c2d38039099e28bc16d8a2483eb11342aa889903e909464ff8a2b044e1bd437b86f9038e129451785b6844f025c51187a90b4e1a5451241f5944a147424388b70831067e49686550a760c6c2b38571019a392c726872f0afa1d942ae4165907629ba04bca250cde056c04b8a2b1076170a09fca250cde056c515883b0b85025e04b8a250cde1e2c26f86f70dea1be40e3813e819326cc0644163944a19bc3c584df0dea1bdc2db413f82c60e2451789ff094904b66b5858c82530db42ee4097812e28ac41d88e104e208ac3d5879f15aa09440c789f500ca04b43ef89d30f9e0e2401a844d033e13cc0b283b71342263432386c502520dfa064cd570461025e6de877904e209443d5879f15aa025c6d489d30fbe20ec4fa8163019215241c440978ef209c41158a2906be379c128818f0f9e27d44fe8ccf0f4a314c3d48bcd063e17944e5853f0a8e1e7c56a8a2502b612f41ec81f5027e06844cb849909fe03ac2ac80970c2216243f386a50d3e1b4405b8d6b09b238ec01d8969044e20ac18245f98ede11a2257c707108e24b42b88567063615d432188250ede10e2182c8a306090026257843100110da6629836884e327f4667822b0f4a314c3d48bcd063e17944e5853f0a8e128c6b58dbd0bf2379c71e8ad5144a056c1ec81f5097a068427f8a3b1366162423484d91b5209c443887750b22153442383a50c8614ec18d85670ae2277440b8dc5083e355c21444d9936614e41e280cf1b8a211c40b84d88bf328a43d5879f15aa0aa42598155145620ec4fa80650fbe274c485819f02ca263404b44d38aea15f426944838f521bc432883ff0905174e2ba84d389a6174a2fac1b3145d171616a87310e0e26bc4238dc50b8917c65218dbd1b89171640b85c48bbb190c52185dc8b8b0e944ee83810b89179e41288470bbf190c2eec92d0b8b14ec2ee44d9874a277432a853b0b8a0c6a049c4d901260c6a2eec5710ba7159c18dc9ff0635118e4f18306878b355c2bb4371896a211a183ca230b4e02e2134c66f0f52118a0a1c3711465033e38383c50a9901b6517826900da050c1834041944601042688774810b02142df80ce8b6328944c786d10b61170e31f8a2b132e23843ef8063011516ce2b48388827f058c09f4369944a30fc1b444cb9076152a25ecca5144e16cc2654277897a09da25acda705aa1cc46d38a2b0e0e170c2ef84b48b93289427f86cf0dde018a145ca150a69018e0318a2480730a2c01c4399873228c22e2c5ad0acd0e662158398827f1fcc09f838880c713fc031454991c2152443a427193a623843ef82708b6f058c1c445b591c2200c3e98a4481eb07cc07a45b3863e314c5128c3f0b0a28542da45af979630fc50a89b702050bf62cd82fc8a67277432a8533063616bc2d6c571019a07a42be45ab9c9e07a42ec4597820614d206dc81301b608d22a8c92d0ae104c60988550804f18ec01345358a6a132c2cb85568b3716f40a988888a9b1c1c0da85790a99160e6528a27086e14da1a4c349144515fe214841e8aef0efc2d544eb89d62acc18a454d9b5226ba272c57d0199134e7278542887336f4269413d8a6a04f215dc81305750b7e2a685dd0a9e0df421c861f1396133426382d509c903ce079813b1ac20b7a2b9c11d024a15ca20dce550835033672a80cc8a8739542a145759ca6106a2b8ce530199157e7188e408ab335842b8453b9cb616b2299ce5b0b6d136672d853a89ab29442e244d38aea1712263c4d90b8912e6528862a88d315d4315443989721f12118c2310aed10be1188db2883f27146d941a58f5a06942f843b98de20ee21a5c34b14650d164ed834482c7043c0b142d18ab228aa15dc2bb046903665158a2504461e4433780d905a10d26289834888331b3436885828827314c18e402b8056071c510859b0826289c3d281b71449104e01581c513fa28ca15dc64b09a900ae01589fd1465081e35a820683f7265c3ea85328397205c0fd81ca8057288401582ba878b) (q (ReplayFast.packedGroup 6 0xd046f3816910a606e45128c3f084222440f8824913320a740f78bb70256077c0cc86e10122272c48c85eb098e082c0d9881304ca13e40c8841d047a16e40a68172841728945188d571b7a28bc71e86650a8e098427f88150a3a111c6c0820b0d9a154c2a085aa85bf23ec3d384df0dfe1bf42cf85a70f5e27fc19e82a114560594176833505d61192127c55f0b6a093c0f485d90a8502c632182de80e300ac058807085bf1544125401380260b8423c84b30392129a15dc5d50b960a3a155c381051f15c41254025944202ac012424f88361712125c53b0b8908062408a2a81130224513419d833a28aa0f6c66f057501f603e8a2083a71ec424b40db8f9e036a0d8ca3507d106a651b802a822b045c1824107820e04520aac1550055061e287802a8013092c004417b86be00aa066c0cd0055043e4ff8350821b07144fe8942815f0b9c4fe860a814707b42c1409183320dbc0d4408194621272033c2010795014602882eb0b85014602882e10b7d01465148081005602b45e5853f00ce28bc19983371462061c281854f06fa288c3d38ccf0d2638f46d38a2b015e0fe402881d30592355c33e8c5308fa11645128c3f0f1602442c28c8f027a2edc14584cd05aa36f42bc80b70e0e35ac4238731069a14cc15e8577055626ba040c06705de028c0408a3081471a4c0154081945600ac12980af015a288c20887a70ada0ffc0868a29064a28942db852b0786028c3b3812100ad019e51882ef066e00ac0568a23010228a42b68a2b0d26094c05980af06660144196851b03620cdc0158d5705de02b45118a2914560ffc3d383ed015e0fe41998105021e093c514802b199e019c515889f076a0c0c12a81170242288c6b583ff13c615b43d38bcb0af236f46d38c530cf6194428983dd0906255c4a4851f02f605d46478a25187e04f471d8e4d176e17842dd82df051616ac23d811f0739093e03386510d12144c42286c88363019c0d883b50fd2204c14741b18ca2288c51483ff13c61e9c512866f04d21cd412783c1063222844d1803d11aa06c43c984d2851f14bc11a408194520cdc01580ad17961a4c5118ccf015e0ccc5128c3f0cde0204647828f00ce0a2a147c33700560ccc3498067005602b45118a2f07f2289433780af1ad636f46d38a2b0af2355c6678bcb0a7e30fc071854f06fa11f40408c8f0332272c26680b70b1a1c1c423834d0e6238f46298a150ba20f54147864319460bf415e89dd0aea0c6c2b885668ba336f46d38a2b0af2355c5e5853f187e038c2a7837d08fa06644e584cd016e16343838847069a1cc471e8e29033d171e61f828a81031e2c04045c58ace0c6a1f6c3ed05d600ac0e4869288cb0b2451443ed93fa28ca177c2ef08c90f1e4f183ec849b38a409440a3944615b433787a513c60ffc2958269078e14bc0bd824d0145159e4fe856684e327f413845c393fa28ca2dfc9fd146501de4fe807689df27f427741f593fa07d22dbc9f9146509464fe825082c727f40b145b593fa174a0cfc9fd033d04a64fe8128895f27f425745ab93fa171204bc9fd012d089e4fe8226827f27f409f414393fa050a20dc9fd083514ee4fe853a8aeb27f42ba459f93fa28ca213c9fd084d0f6e4fe83da813327f404c454593fa1512252c9fd094905064fe8140880f27f4203441793fa105a1aac9fd06a90a864fe82a0829727f40a540dd93fa0372165c9fd05950ade4fe82b6851f27f4147430b93fa0c2a2bec9fd0d6d119e4fe84668af727f448b429393fa0a4a2b9c9fd0e3915864fe895889db27f4276455d93fa1d7a253c9fd10c911b64fe877c88bb27f4253433d93fa0cf222dc9fd08b902460488a3288b311b451943e193fa17a21a0c9fd08b502e64fe83e080eb28cc512800d144612cc47d856d048a116418883410f4e236441d8075144a00341124075945e0f8403a80b900861f5c40942258ae61e9c112427184e228ca2acc4290329155e2b1810c8aab152c13441b18cde13ac4d0864700b61ea447b85db018606c416e889d0452064c09c4549935e35ac398407d8f6a01f2255c4ab11a10af66de8579135103065118a2906b60af406080f081ab288c3cd8a268143028418b4025875e08ec01280d48a8f19944cb841c8a6f288c2d380b88a6328e4448450f85da070a1fdca2f07f6174201cc0390055140e0718c3e89a30abc01e88728153288c47d84d080bb02a402e40f981f2288a204ca250f22102205cca271446063405c44ef9446250c48a41c19456226c29840c78382031a20cc47905c20c441e48747144d097e2e7825e86eb1cc417e42dd9136106427784d683c31b3c365887881f303e43df409393ba195404941959456369c2bc837481470f7411a407f8cb601fa021c7a50c8a2904021819503261b1c16e893680af028c12740198032007c010805680ef28cc03b82ed016201c40f081f3080d06761db850f047905e623d84790cbe05e415240a181420672112c9e3107628944ff88fb0212138c2a5818b0762009c16e872d04421452013c65103160ec411289a11292009c39642fd991e0bf2189c1c7038a0c4a24bc8fb0a2215b42fb44499ad628ea21cc5570aa6039c19043eb9456265c2da430f94160c3a044ca230ada022440980e4822b289c08a8496832f1b640cb410d913223dc1f5410188ea314c61f8a15191e) (ReplayFast.packedGroup 6 0x15b451482a9005612cc47d805f08560e1c0a287a50b3a20ec26f810b144a1cac44880e50f0e088408788d713f609d40dd4085848a0eb429b406b80ea28a451387a5096605ec511856d11f60914293851100d6041c1d6808901ca0f1c0e382b7145d01d65138a2b00d628a4515817b1446041c2598a270ada0b8401588fb0a4e1444122834308f2020c18b8075145205ec51188fb144e19440d984d880eb28bc15b81c7031a06043f9889080db28a451384b300da28a40068a2480db28ac0bd8a230ada23ec29386b900d617b426c82b70be901ae25989e310ae106202ecc8f187e289c3d28ccf0b2e099415a81b7176d01664cb8a248047078c51340218b8e289200ec3b10879002e0ad808a800b00ac51280a1035a016401580a1144a12cc337800b145e0e1c00e88fb000a00840058a2f070e016425981c5032202e4159832f088600b404d4021944e0b14514805b05520a1404d82a3065e029403381c7029627f403a4005803a23ec0058a2f070e016401580a1107623642598005038a05240c88187017216941978443005a026a00ec00b145e0e1c02c8a23000a07140368190800b0164002805b14520aa41ad809a800b002c517838700b200ac05088d9096600140058a2f070e0164188809d09660cf419a832f003a0e1c0358442803b0eec221802d0135001651387a5144a19bc002801d0dfa192c0b882be803b289433787a510760014010810502261bfc3f8856b01b6137c46b89f513f6231c46687350f0e2244361885b003a135a010ca2506ae08d451482a9050a0d6c16388e1013e00d43e982cf104d00760fb87108017289433780590056028441d80050016289c4f187a514520aa400e8a2306b6026c02d83b3119a078200eca2713c6282c083801d036623ca00ec66f0f52132c13e400b80160aa4514400b8056071402c80a1000a12cc00580cb06f60a4c138846709da102c197840f091e00e423a89fb144a19bc015806507460e5c0f5820d03e6096450684cb00ae03aa005c02b014223844fd8a250cde20ec00289970fbe28a4005832906620d6c51187a90996062c09980eb159e08f411c87930f0e262c04282dd02be142a005c02b007202843ef8021003a23bc7148c8f187e0a740958ccf144a126c1b781991396355c26688e118a636f402c883b0046091c2de8005096628a46b5809b1232016c192805d0242045c265817914462f342b98155051638ec6d38415096a0054005405d9aae333c6478c3f053a04ac512849b0332272c48c84370cde161462984b3005603ac39a879107662edc3d487a502a2288c5e680fd194a1cc407f8155133a03241828da7085e097c2e7819506da0aea02cca29086a10ac2128431199e00e46478c3f053a04ac512802b0142003424d819913960dbc2c28c53145e0aa46de801d0046091c2de84b31ad6128c0818a2705a228ec19280590f5a1ea45118bcd041202b40aa8a1500a6369c2b7858d078a1c1c6e28a43074a050405883bb019611d427680c703e6017202cc5bd0072323c61f829d0256333c512802b0142003424d836f0332272c2518d6b145e040c1688a3b064a19bc2c28c531b7a00740118247000a0c540c58a230412016c3618059145e00ac0508a250c9a0aa441d800509661a8439a86cf0996288c0aa88e1031e0d5c3ef892e841300e451381c50552323c61f84b3199e00ac5118bcd015a05541ad8a151b4e15bc2c683c50e0e371452183a50162032c1bd84ee820719bc41d89e30ca21e9436388cd03c1002e667800b08fa189405b81291b8a26bc39882d1020501b624883870ae611c40158a29004200741ae80ad06b6014c03683d709b5039e5e58a231252039c2fe4081991e14d41ba401591c21f7c4cb864f04fe0e22000cdbd107635ac6ab8ccf0072323c00b8015072623ec514808118a60b642d385a5144a30fc14e849b0332272c48c80910f5227d44fd88e10412004400085790e0a0e64143899902da05bc1b38263144a19bc470883b0726005c0088281038a124421383e108f611c40bc8065054a070416b889904b603aa131ca270ada204c1a3846f036e1e1c5db82650bf20d4423c83a90e8e098c07287e30586074a1a8ce3d1aae379c6d3858d0e0e211c0f480650b01096e12d887e868308e41a38a24845f11e411743378af20e7a0f2c11d144a018c07582390f09076e0ed8a8503c901c61dd8071046500660e28018866715e44f6432d85aa0e7a192cdbd05d5040e61f829d08e6040a165c3bb0595078e3d28651024215941dc85e10eda078a18dc579073d03be18880ee8633077c24f8bb6860b36f4383430398a60682058ce3b145e38a425b80b085b70e1c1bd82db145d07a639889af1b8a205c1a689dd0b5619540f484e50495072e6e281ca860316442a642eb897213542bc85a0851f190c14742df9b5236f426342d1944e329429642b589120c0450a4265987e077c2448596841729241c782b4814328ac041847905c20d0c05041f1891201845db41ef91ca06e611182d08317132c0c54191945e0f6c0a4ca2f0922052404e417389ce0d2c13d4037847200da0b4c1c50c121eba0b2c23908a9029e3d384df0dfe1bf401a8d5719460b7c188856d11f636f42d389fb13ea167c11587af13fe333c5188c8f145235ac156816900be029c0b24169945636a423c857d0aba)))) (q (q (ReplayFast.packedGroup 6 0x1fa40f6401d944a00742ab88ff027101263378a248017002c51440358caa093a005c2a90966110c2198ccf006a2f34026800b0072289461f8c8f0515002e0058039191d002e01a84b7055212cc22184331b7a004c6d38a2b0af22f34098831f199e0dbc0cc89cb144a19bc24c80b71076085c6ab87df11c20b5438380490b92002a026c1c5003d0126015801f010e001427384b3021a288c1ad80ad0552110c218842509fa38ec2018013145615e46d38dbd0092007c0c384b300560ae40298d7f1ad61cc44d78dc5025238a423a80c70595012626d84ef075e03ec23580e1023e01ec19d80bd017500d615484b30886085c0098035144a28ac21a8433009228ac33787a9062a0ec41db88fb13f620ec265818b0e5a1f7418889d708b611ec22682f111c623744a783de80931ea42598519068a0fbc51283b1062a152c19f40438e0e010a01ac1c5003d004e00f84b305c2004c188845c802712cc00f82e100260e4c23c8560802700d40078012806b28a40bd8bcb006a314c0988a230f520c7c154801f0a8a0b842598ccf00561a4c01c874b144a30fc647813d06b20d4c3378a15038a0fcc14580910afa28bc1c683b1009220ec04a85548093007c170803907e638ec51784b3038a15f40a1802b010611e451288d914520aa40bd8a2311f615146b583431b5203342c687e305be012425b838d0b0a00e46478e291b7a333c4cc88610b121c1c0948dc5078a15bc327846306921fca024c04704f610942024047805608dc255403594520aa4170802b096605ec51188fb003e15141a180050866071423c808307e611740a180350afa090418b8a2f091e23641c6839304e6063c13c8291051a10140238239046e08b405f84bf00b61ea410381bf02ce03aa023c4b30456007c0e2857d072a00ac1c98693006a11e451482e10686034c03b8048807f06b4512403594520034512401f999e01b46298ca30072323c5148a27003e278c5178c3f053a0f644e582d9144a126c1b786e1007e1cf465d8553093236f40358da706220e1c01a84c70966071c1bb8e2900ea15e4383836d080211ec154870513320cf41778e3d1ad628942c28c3f1b4e15e46678d570fbe03645db8489010217c40b188e104fe0fac0c1403f999e01b46298ca30072323c5148a27003e278c5178c3f053a0f644e582d9144a126c1b782a909661c144cc83870856051471e89d913c201ac6d380750af236f43d2805d093202dc01f85c10c8a1b2c02380351ad60a5c726870703261d8414a8599176e1e4c2d48929078a37142f883a50c86092c6ab85710b0215644ee403f80ea01ac5148a27003e278c5178a25055212cc3828999070e0c4419e805105de00ac46c832b0682231c46b80df0d7a168c1db8450806b369c096401f944a007a018c83b09b9007e5138075003e28bc5058014803f01d4513801f1416289400a401f806a01b451482a9096601d40158a23015a10ac1c38145144e1e940028a25003e095c39f83af00b62334060401f800a00ac51482a900ea10ac01a8a23015a0d6c259883b00da314c0358bcd01fe0c7c4708387028a289404f808b199e30fc647828b006200fc4448871144e024c6de8e3d0112007c07b804d04462edc02f404d8fbe1bf437f842b070e0aa4259809f11c220ec0a283b7047a14144e489cf01361bf437f8a2306b600ac05680a1037a1f9402640a1911e023c3a1816101e221ec0d2409b89d217fc02640898966001451482a900da314c03a806b085600d45e6802b144603fc18f88e1070e051441d8a25013e022c6678c3f191e0a2c01885791b4e36f409882031396328c29f80a306e6126405b8369111224a4096870710e238f46d385791b7a355c2bb8d6b1b8a10a45218195074a2774477828e809b08d427c881c807f288c001804d01f20edc11e808f07ea030c44740318af2369c6de8ccf0262080c4e58ca30a7e028c1b98499016e323c61f8a15144a161441d8e3d144e1e9412a812305f6227c2b28789112200fc01e80c31ad600c46ab8081096a08ec6e28a43074a02241de814d0401024e03a88e1107601ac51387a50126227c27d850a812701d40358dbd00da00d45e68a2514520aa421584b3070e05140158a231076238404f808b191e03fc71e8a27000a21c4049811d09fe1b3c23f85230f222edc02f409380ea238441d823d0fb2233446b85ff0e21017e2bc8da7199e30fc512828b18a604c418f82031396328c1b48929025a1c1c29f80a306e6126405b858501e626bc6e28a43074a355c02f8d6b032a09ac049408b944e1bc42e482991325022600f801b144a161461f8ccf07a20f947148e4d0372190c5db81f5063a065202fcd571ad610a2021c84703d100d651480430966289c044808b0dfe01b417781070ada0aa42158387028a01d43d2810911f6227c44d805f007a289439a832f11c20b1c4508645006a145c0dd408b88560e1c15484b3013d02260218a27145201d40c682ef055210ac1c3810911b20edc0e9810f11ae053c0ab86dc810b0dc40f44043820e289c2b6807511f602140838a270ada28a4154842b09660e1c0a2806b00ea01b401581c70dfe0a2413880890b3a20ec08580350fbe027c0218a44811301d4513856d14520aa425988fb00be041c2158387028a01b412283f1075a06bc0218306810b02140c68075144e) (q (ReplayFast.packedGroup 6 0x66430f8625199e272c48c8a13036a0c6c423806b199e28945148a31001a30fc14e849b18a616143ef88e1144e00e4647805d003a099437e867f176d01ae0028e3d1ad615e46ab8de71b7a07a2034ca2714160054512405f8b7a054c01c84e7038a36046bf8833096200ac17b89f5027101662f584c680ab1cc418040539ba216aa028c31f02b2038a027c15d194901360d182668093072422b82ad0751011e6ab85771b5200345144037994617f401b403f991e165c1ba40379aae323c214859b0c0100c60028de70e6214e404b8189095d00b60278494800b0014518401f8e5603bc022400f8f0e086a005cca3191e16bc07340059452007c259800f145e0e1c248800505de0cf2002c01f000a00c4016800309ce002c0078a2f092212cc1c38a25055210ac4cd857308f60f2451581c50cfa00ac08b87df11c213c40f24031801e28bc1c382a90966007c24880390856002c512899b0ae611ec1e48a2b0cfa001401582570a2a133c4c58239176e0a7c01880ad075e034406b810b0fbe13c2018c00f145e0e1c259801f09220f246d38a2b0af236f46678c8f00160cf44838c5305b2289461f829d093606644e5836f0b0a122429a8499016e00ac00282570e1e13b43978e291c7a2f2c09d812d0e0e0f146e28128805b007c0078a2f092212cc1c383c90ae611ec51588e114560edc3ef8504803b0a742398ccf05a207c429a400f801619f400f84b30056236401c81c5001e0d0c170847901060fcc0bd857d03620e341ca83930d260074018816b009e01c403b808f0472098451188fb144a00b429386ab0be500c600e8261003e00e40e2802b001e0d0c00584b30afa020c1708479072a0e4c349817b144623ec1c681b107e6289446c867d0f520ec4016829f0052129c0388077011e08e429385f311a611dc3548531098900b65118a250c2a265c204851d037e086c068873510ce02a200ec02b001e0d0c01c800b0966007c0e2857d07ee011c0bd8a2311f60ff41c98395071a0b8422e848f03620fcc23c82a9000a0e5c27381f300aa000c038802d14f6234c1fd400f803e00e40e28a250552002c33e802b1456127400e847b006e1ea41d884cb009a00b401f8a2b0af236f46d38ccf0072323c61f829d02562894005849d093606644e5800f17960a2c6298a15003e007423d8573006e013409687070cfa1ea41d884cb0c222b8c1b78499016e0ba471d82a904c200c471481291b8a01241c681a6807f0e5c01f8211041e012c22d84070a420ff419780c505810136512800b0cfa1ea41d888fb1076007c0e2804d062200fc396806904ae0eec0b6825102de04dc09a404d88b60e0c203403f807200ac00f8397144a132c005867d0f520ec447d883b06221cb4025400f803a11ec00f8039038a002c002802b015a061c1ad803f06b6007c01c8187145600dc2658a250016127433e87a90762007423d8c3f053a126c41d81c5191e0aa4667802b001e273c01382d1009a28ac24e801d144a2b8c61f8c5300a212245db88e511ae1ac2028ca2b0af2369c6de8ccf0072323c61f829d02562894005849d093606644e5836f093202dc0188e2904c2007c00e80370cfa1ea41d884cb0c222b8c174847b0ae638ec154812d0e0e04a46e28049071a016449e404d872e0844107804b04d2148418880c508b60ff40ea403f835200fc22d8069072e139c0f580f48097049431d84bc804f132c47d87a91076278c084826d07fe009a024ca25001619f42c28039191e333c112856f094100c600f8a2b003a11ec15484b300560dec27680cb074600c420540378072007c00e847b0ae638ec6678c8f187e0a740958a25001628ac24e849b0332272c1b785791b4e07140158dbd000a288c5e68087015a061c1ad828b09ce12641cb80b700d200fc01684b709b6012461f8c53179a28546678a250072323c145802b144602b400f8573145620ec6d381c5000a136c1d780f704ae00dc511802b003e02b451285850072323c66780e90ade0f1201bc45b03f20e3432889e3070a00dc1e24049825a0ebc6e287070a0e093201fc4b30776129a01bc1ef060500c6005802d005602cc00f848f062220ec24e81c5144a19f42598435084a0ff42b0832f09de132c2758268803b28ac3ef8039003e002c33e8a2b002609441958339005611d4470883b038a001416687cd0e4a226c06c803701d5004e51588e113f620ec51287df132e019415281c10e4a21ac44c80eb0c761e4c3c3887f04ee0eda005c00b145e12cc2118a288017004c515803f144a28a40058013145619bc1bd8393072a0e3400f80950062002c1c6801314560dec04a82a90cde007c0e2839500560e4c3498005047e012c273801d08f628ac3ef899711c202d41d68048803b007c002800b072a00ac1c986930552012c273838d002628ac1bd809505b619bc00e81c5070e101c17b83110fbe265c47081bf10d614a40ff8063011a273c4b5883b14560edc0ce850b02ee05d411483ce806306a40388a23011e1ea41d883b70061012628284f10e4a07941db401d802628ac51483a7003e0014005839500560e4c349838305da0ac4514804b09ce004c515837b0fbe08fc225844f05de07141c6804900720e5c17b8a250976265c43583090a5207fc03189cf079a25ac12a823b00de1ba400e8a2303f223844f18789082a) (ReplayFast.packedGroup 6 0x12940cd81c308ba15ec247848b194a14f42c3858b081211f471d8393094e38a403889cb0ef62edc3f683a1099a110422f829f05a200cc09f816b0b29000e5188a2f070e1ea456289ff144a30fc3378379001e11e420b8a27003a0064001831113b20e2c3a3846d015e071c0b481b7063228a46ab8ccf000a00e46478c3f053a04ac1be847d033211842668a250f0e28bc20b8a27158a00ac0e38341000202ac0e48a3113fe36f404183871c7a27ec4fa8de70092084c2c08c5300520174249855b0ea607f444382f51ad636a41928052800727fc5188a2f070e28941bc8039001e11e420b801d0032289c2b6802b0106265c33787a911f600044fd89f509c61084448803d01d61cd411c877b0f0e178c0c68593043a0f3411e814d04c21a1c001851105361eec0ed821f085a02740338453014a134427a401d944e214c3f98747020d00666b589ff00022894007802b000a00e40418a2f082e289c00c8255000a11e45188a2f070e23ec41d830d05e601143958a29055e03b401e83110e8e10ac439806700e611b417f80a5004900666d4856d08f228c46de8ca3187e0a7433783871c7a23ec66789fb13ea355c00c81c701da1dec2008249014e22445db8c53093605f4456817f091208a401f85810099006666780050072323c14e812b19460bec22289cb1aae24646de837d08fa133409081170b1202dc51387a911f627ec4fa8ac51bce142438d83190f0e276437085810aa617ac021400f946228bc1c387a911f627fc515883b11c228a42158dbd001e05e4395889f003e0c44285814d07c205dc0e381c5052d003e5158579000a00e46478ccf187e0a745128a311076076424d812b1ad602446d380b70332272c62985851c7a2b146ab8de7001e18d431d8a6f10e20074042400f945615e40028039191e333c61f829d025635ac0488da7016e06644e58a25132e19bc71e89fb13ea355c6f3806308121dd45db848907ce0d4400782268003333c0028d57146200e46478de7179614fc095837d08fa289461f858501c606644e584cd005e329416880191456369c2bc82d5065a28a46b5800d18a628540408305108e0e940208ccf000a00e46478bcb0a7e04ac61f80e30332272c00c8da71aae00bc168837d08fa13345158579065a379c16a80011ad628c421b8ca5144a28a40068305108e0e942c28c53142a0204511830d11c220ec03289970cde1ea447d89fb13ea2b141d880310242049410d82831316015c5db88070a4a26741b583630069010671e82bd00d900c65158a25132e19bc51187a9076e142c21f823d0a42202c415882d090e1e8200ccd57199e001401c8c8f179614fc0958c3f01c606644e5802f05a207f4000837d08fa133451289970cde00ac6f38479082e28bc71d8dbd096e28a400c877b0a2a00c451289970cde00643bd85151446000420b8a2f145228c41bc87a911f627ec4fa89ff1076003426582d3076209a42e6834500fd00c66d482d505be35ac3988031019e38a442383a50a0e082c03640198002001401c8417145e12dc6de8e3b0056020c23c8d57199e323c5e5853f025630fc0718199139600bc16881fd038a0df423e84cd144628941bc89970cde23ec5628de702ca08bc4e6801903ba0e74130832500c60f8c3f983890b66137435784c110c605f46b58da90096089a017c039000207145118a2506f22b14015856d005e105c517818f13c6204c00588b4805f00145628d6b14520e446ab8ccf0072323c5e5853f02560df423e8c3f01c606644e584cd1446289433787a913f627d45188de71456369c0328579061a003407680210a120b54398832d035616044d781b5108e009c035400b868208544e64001979630fc0718a2514461ea4667800513f627d45628d57146200e45138ca3072228a46b58069000a28c45118a2506f202245178387158a289c6b58a2911f627d44fd83ab008215b44cb87a9199e27fc0158d5708f2022c0e381cd03920d040db8213001636a441d800101ca22f43a38029005e1d4a005ca23179630fc07180050072323c65186e1176e10e43988a2f1462068c38281cd0392084c0e384791b7a14fc09581991396246421583871c7a289c1be847d099a23ec6f385eb00b200c403b8e29108e0e941d1839b00da019c14388bd04de00a40178c53020217bc03e800b06c6073c2c740699456369c032830d001a03b46298509142a06ac01f858100d1022e23c8a3113fe0e1c5138a230f5223ec56283550716214c18380d50ef6086a044c18f061d00d62eb80871c7a00d2043c4b70555006e00d8003144a00e46e88dd3071e22ac458863b043612f403dc239139901de2a681890e0d01d6327838880e3020c404880d0b7a054c0b9406f9b7a001401c8437191e379c1928301108e0e940a0806d089e0b241b48929085210bc0e5404d976e38f46e280050072323c61f829d02560df46ab81df0332187c4e584cd00d2379c0268039191e30fc14e812b03be06644e58d57142635ac48c404d85be06d4423800513fe28c41c380691456328c5138d570072323c6f3834d00da205c1b18dd11ba6061419188b1115611fc4438643049615c44968e29145235ac21489290b520ab40a3855d0752013404c406d93ba19542d6824a80d3355c0028a310072323c6f38a291ad601a45128c3f001a0a74095837d0936))) (q (ReplayFast.packedGroup 6 0x16041df81a3064a0c0410c8847074a0e8c0b14011802e289a007c00b144a28bc00c8a2f144a265c0158039038a003c08c81210436012c03d400f9ad600e401589f513f611e40e28a31000200240078dbd1aae333c6478003179a14fc0958c3f01c606644e58ac5144a002c517818f002207f402a8d57199e001401c8c8f00062f3429f812b06fa11f461f80e30332272c2668a31123200ac4fa89fb08f207140008009001e0c946f38847074a333c0028039191e000c5e6853f025630fc07181991396355c48c8a311b7a00040158079145e12dc71d800b06fa11f42668a2508f227fc6f38141016201b4172837b09da141c524838f064a205c6e2801b086e323c063811b009e0da401089290e6215fa00dc5870592314c01087310b56107c0378da9085232940d0806100e900665138017941601d2008cbcd01c616146678c8f02a20b445db87a5102606da007cd7f1b0216f40a984b100e220cc273825d05ee04e2005cd57199e001401c8c8f00062f3429f812b06fa11f461f80e30332272c2668a25132e19bc23c8001158a27fc0158a311bce08fc40284f309f211b46b5898b06fe24642c48da90016071400484a500f2122c2538a2f1c7636f403883a9096e0bac50985ab0e0e008442383a5023602c2005c005100a28944cb84f906fe36a46678039191e000c5e6853f025630fc07181991396355c6b5891913fe28c411f846d062219bc4c5835700b62b14279837d08fa13342c2802b1bce289c65187a50dc217ac16f800b002e0e4c2ae81c7036e2edc0a8800f047e005c4ff83930aba071c27c8805132e11e4015808305ca13d4153846d06220a1c427820509921f8c1b0851704fe230c38d400f945e38ec25b865102e236f4113400b9aae333c0028039191e000c5e6853f02560df423e8c3f01c606644e584cd100a28944cb84f906fe35ac48c8da919461b842f582df0cde2b14279898b0b1208fc2c28a311bce22f400582331b7a1c1c42383a50022355c66780050072323c0018bcd0a7e04ac1be847d187e038c0cc89cb099a2014512899709f20dfc6b589191b52328c37085eb05be379c3378ac509e6262c2c489ff047e22f4518800b1b7a1c1c42383a50466289c236831106ae161425b86510032003c01d8a270ca227fc518823f08da0c44512866f132e13e44c58357100a2b142798479005610340a38127069e138449a893112d2208c3f3802307a5003e71485d5049615c400785ca8033289427c8997016210341a784e1098500465178e3d00da003e40b8dc50102248c50a87910a8e314a005c00508f227fc5188de705ce36f413883550e0e211c1d280b08007003c0018a29031e1ea45628a31144a30fc337899706f2002c51588e1001a314c1d8801109122edc1418409022a06dc27b86ba8023002c6d38a2b0af2355c66780050072323c61f829d025628940018a291462003424d8199139635ac04883e7065a0b541bc80890cde16144fa89ff1bce009c1998ca5108e0e9404082bd00da021c71d85cb084e38a2005c003144a0de404481c5000227fc0158a3108f201e40058a2506f2265c337800f0006063c3d489fb13ea2b144738283081206dc28087910c6a13dc3cb85b30eb20b8c368824309b9002e5db800b00220b94253400b800a28941bc80190072000c04481c5031e1ea4562802b0ada204c32889e300161d5200cc003011228c401c8dbd038a27fc2528e3b08f2355c6678c8f187e0a74095837d08fa00045148009132e19bc00789fb13ea00ac6f3845f0332272c26682d103fa00641298395023e16cc08684dd00e235ac19287310602211c1d2806d0162103428a82d31b52082a00cc019000628941bc8997001e0a7c00d829f144a265c00e87db03a2079c573881c803b2894337899700560a7c4c58039010611e40018379011207144fd89f5158a00743bd867301d5007614f8a250cde1ea40b2850903ba1e1c1308365090a0f3200dc4dd0ad216cc32d8635003e044200cc003144a0de40448001005601e45148a310b0e08cc3f68005000600041d08d57199e00e46478c3f053a04ac1be847d08be06644e584cd144a0de40448a311b7a07144ff84a5132e19bc00787a913f627d46f3803302d6314c1d8848907ce112400e80050072000c51283790112071451889ff094a161466784490f5219bc1d88d57191e30fc14e812b06fa11f42668dbd0056020c4cb800f11f627d4286801b0af20c342a580271ad6202c2b787310bf21484118801904360c2c30a401d9316162400e80030f5219bc1d8858906f2022451880391b7a07144ff84a50b0a003c47d8ccf13ea355c64787df004e1cb46b5856f095a1cc42fc8231003100766d4801b05aa02dc3ed8707047a211c1d285630162137449a88ad114a007200fc77b088100762d8812e8037000c3d48a250cde0ec46ab8ccf000a00e46478c3f053a04ac1be847d099a0de40448a311b7a07144ff84a51c7611e40008a290012265c0158de71b520b5416f8019033604340388549036a371442383a500da02c440b801b05f100664cb80051462379c1c6837b10c238a42c488250e0e211c058400f800628a4002818f096e000466789ff0056355c5188039191e379c429883b119e21445158da90d1211e45128c3f132e0de40cb829d011201d4129864d0c6a04ac1be8437038a) (q (ReplayFast.packedGroup 5 0x2c5158c8f199e000c5e68a311452014429f812b1ad602446d38d570332272c48c89f513f601940008009070e04340e2849107c211c40038a13066e209423d883b144a005c06c866f001a1cc40078303002626bc42384291c7a0d8c0364011800a002c5158d6b1aae333c01c8c8f00062f3429f812b146228a402881991396246404887df11c2369c6f38ca30dc217ac18d8a25187e005c4cb800d04fe1cc46298011142a38f417e81b5108e0e9415e806c802b002c5158a2f002a002c5158ccf0072323c0018bcd146228a400b8e3b199e001401c8c8f00062f3429f812b1462002c5158a2900a206644e58d6b012215e40328da713f6355c6f3832d001e211c1d280b108ea017c6de81e8802b289c50580151449005e512800d0041003e6678039191e000c5e6853f025628c40058a2b145201440cc89cb1aae369c16a8332801728a400189fb13ea2b14512800f082e289c3d280170032002c0e38313036e1e1c00d8c3f005628942c28ccf176e05446ab8d6b0e61006e00d88710b022764400400b802e00e451289970cde161461f802b010611e40018ccf1aae007400789ff14620e1c150848d08f20d5417382e501ba006420b8a27001628942c28c3f0006333c562802b1aae08dc116834103ae0c9c40981fb176e054400d83bf06061994016401d845e0774524826108122edc00d81511ad61cc200dcd57199e001401c8c8f00062f3429f812b06fa11f461f80e30332272c2668a31001e00ac5128585176e05440fe83250016105c0088e3d1b7a000407f8de70602211c1d2806d003626bc6d48d6b083e00346298036803736f466780051bce0af46d4804c8033005c512800b000a00e40078417002238f40018bcd187e038c6478ca30dc211e451889ff1b7a289c21583871aae333c29f812b06fa11f40cc89cb099a265c33785850056020c00080ff1bce32e42a981fd0036355c66780050072323c0018bcd0a7e04ac61f80e30332272c3708cb90aa607f43d28dbd06fa11f42668a25132e19bc2c2802b000203fc5628a311bce071c0d18341036e08640ed8bb7074609841908e2900c624a42c483bf04621c1c2348847074a067c0368da9057a003400c842e8037037415089cd06960bdc246822d00c610241938589176e0c941908929077e0c0442383a500da205c6e28047082610ba00ccc531339005e512800b000a00e40078417002238f40018bcd187e038c6478ca30dc2289c3d28a311b7a10ac1c38d57199e14fc095837d08fa06644e584cd132e00ac041800101fe27ec4fa8de70b82086c14186450aa608e43bd8787176e0a5c0fe832109521d9c49489cd03b6) (ReplayFast.packedGroup 0 0x876001401c801513fe00442138e291bce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800042008806000080080000000000000000000004010000420100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800042008806000080080000000000000000000004010000420100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800042008806000080080000000000000000000004010000420100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 58, 76, 86, 175, 187, 205, 206, 215, 219, 229, 234, 251] 0x800042008806000080080000000000000000000004010000420100000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
