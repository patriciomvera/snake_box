import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x152874)) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1b617c2e85b) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fe37c6789f)) (.fork (leaf 0x12223c46889) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfe1bc3382f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1d232463889)) (.fork (leaf 0xd219c31827) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d239454869)) (.fork (leaf 0x17627c4d893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2102202402803004)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2bf)) (leaf 0x2023045f8bd)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x13e2644b893) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e6354698c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1622b4558a5) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ba3344684d)) (.fork (leaf 0x1d61bc35863) (leaf 0x120810))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1da3946686d)) (.fork (leaf 0x1be2844f81f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x13623445883) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 57 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(start h 7 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x185703604)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1b616c2581b) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1d639471863)) (.fork (leaf 0x1a62cc49883) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e2344668c9)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12681c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1d22a453889) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d63346588b)) (.fork (leaf 0xe21a433829) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x17a2744a81d) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be3746d8cb)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xe214426849) (leaf 0x13a2340e80d)) (.fork (leaf 0x17e2e45b897) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1aa334648c5)) (.fork (leaf 0x1021842c821) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b22644a889) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xfe1dc2b837) (leaf 0x129822))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023e460881)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1de3446788f)) (.fork (leaf 0xe21b43582d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1c22844f891) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ba3546685d)) (.fork (leaf 0x15a2744680d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x720dc1a833)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 60 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x154878)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xf617c2d81b) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d639c728e3)) (.fork (leaf 0x1a228448889) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e2344678cd)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ca2b452825) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x19e334658c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1422744d895) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c23646a859)) (.fork (leaf 0x104a07) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x14620c11803)) (.fork (leaf 0x1e62dc598a3) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1c634c61883)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e636c69893)) (.fork (leaf 0xf21dc39857) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17a2c45688d) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1a233c6588f)) (.fork (leaf 0xd618c2582b) (leaf 0x121892))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x14227c4e899) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x19a2444688b) (leaf 0x130830))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xde19c17827)) (.fork (leaf 0x1822e45b899) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x18c7112ae)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xfa1742d81d) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1e639c718a3)) (.fork (leaf 0x16a2744c895) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e61ec39833) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1d62b4558a3) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d636c6588b)) (.fork (leaf 0x104169) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b634c6585b)) (.fork (leaf 0x18628c41803) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x107151) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1c61cc33863) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d239c728c9)) (.fork (leaf 0x13e2744d81b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x5602c)) (.fork (leaf 0x1e22c456891) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de33c6388f)) (.fork (leaf 0xe21bc35867) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3403805089e13826048020) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13e2444788b) (leaf 0x106605262))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x20230440841)) (.fork (leaf 0x17a2ec5583b) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 62 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 112, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x153876)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x2023846e8d1)) (.fork (leaf 0x14224446889) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x108a0f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1b234464889)) (.fork (leaf 0x1ce19c31827) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b235c6a899)) (.fork (leaf 0xf61cc3583b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762dc598a3) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x19631461883)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16e27c4b893) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b635c69893)) (.fork (leaf 0xf21d439835) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1da2b45588d) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d61bc3584b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x17e27c4781f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1c23746d89d)) (.fork (leaf 0x15626c45883) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x14227c1081f)) (.fork (leaf 0x1722dc5a899) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 58 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x188f0a2ac)) (leaf 0x1822f45689d)) (.fork (leaf 0xc21742d81d) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1d639c718c3)) (.fork (leaf 0x16a2744a893) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a233448851)) (.fork (leaf 0xf61cc31833) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1d22c454889) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d21e434867) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1be36c698cb)) (.fork (leaf 0x14622c41803) (leaf 0x12e82c))) (.fork (.fork (leaf 0xe214426811) (leaf 0xde13c1780f)) (.fork (leaf 0x17e2dc53897) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ca35462845)) (.fork (leaf 0xd619c31823) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13e2744d893) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021e43b875) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x85)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de33c6584f)) (.fork (leaf 0x1da1b43584d) (leaf 0xd259d338))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1822844e891) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xf61cc1d833)) (.fork (leaf 0x17e2f45d8ab) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 61 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 93 [94, 95, 85] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x15587a)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1b61ec2d853) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ce39471863)) (.fork (leaf 0x13625449883) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c234467851)) (.fork (leaf 0x1e61ec3a873) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1b6334658c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ba2744d81d) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23646a859)) (.fork (leaf 0x1021fc3d86f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x15222414809)) (.fork (leaf 0x1ea2d459835) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1aa334628c3)) (.fork (leaf 0x1021842e859) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1722644b889) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xee1cc33857) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023fc60881)) (.fork (leaf 0x1da2f45682d) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1a233c6384f)) (.fork (leaf 0x1d61ec3582b) (leaf 0xced96242))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227c4e821) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1c23746a8cd)) (.fork (leaf 0x15a2744888d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1f22e45b899) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2b7)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1aa2744a815) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b6354698c3)) (.fork (leaf 0x1e61cc29833) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1d62b45588b) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1da374688cd)) (.fork (leaf 0x1d61b435863) (leaf 0xc758723e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1be2844f897) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x15226444809) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x19e31c61847)) (.fork (leaf 0x101163) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e23a472869)) (.fork (leaf 0x1b62744d88b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x6604c)) (.fork (leaf 0x16e2d459893) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1de37c6784f)) (.fork (leaf 0xde1ac3384f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1662ac51883) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be36c6789f)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xba16c2684b)) (.fork (leaf 0x17e2ec5589b) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(start h 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17a6ed2a4)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1b61742d853) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x760d419823) (leaf 0x2023846f8d9)) (.fork (leaf 0x16224447889) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1de1bc3382f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b232462889)) (.fork (leaf 0xce18c23827) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1de3b47586b)) (.fork (leaf 0x17627c4d88b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2402803004003004)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16e27c4c897) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b635c698c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023e47a8b9)) (.fork (leaf 0x17a2b4558a5) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf61bc3582b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1c23746d8d5)) (.fork (leaf 0x13623c45883) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xf616c1d81b)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 57 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1568fc)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1e6394718a3)) (.fork (leaf 0x16a2644a893) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c234466891)) (.fork (leaf 0x1e61dc39863) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1722a452889) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d633c658c3)) (.fork (leaf 0xf21a433849) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x17a2744681d) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ba36c6585b)) (.fork (leaf 0x20220438861) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xc214426811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2e45b837) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ca354648c5)) (.fork (leaf 0xe61ac33863) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b22844c889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3746a895)) (.fork (leaf 0x1ee1dc33857) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x20238460881)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x19e32c6384f)) (.fork (leaf 0xfa1b43582d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1c22844e899) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x19a2b44680d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xea1cc1a833)) (.fork (leaf 0x1722d44c839) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1816fb2a8)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1b617c2d81b) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ce394718c3)) (.fork (leaf 0x340580a012223846010) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1a233c66851)) (.fork (leaf 0xf61d439863) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x103145) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1d633c668cb)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1d638c5586b)) (.fork (leaf 0x13a26c4681d) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b235464859)) (.fork (leaf 0x1021f43d83d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12222408809)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1aa324628c3)) (.fork (leaf 0x1021842f859) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1de3a473867)) (.fork (leaf 0x13225c4a889) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1aa34c62895)) (.fork (leaf 0xfe1dc39867) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023fc778df)) (.fork (leaf 0x1da2c45688d) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1de344678c7)) (.fork (leaf 0xf61ac2582b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x114a27)) (.fork (leaf 0x1822844f89d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19a2744688b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 59 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x2b3)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xc21742681d) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ae35469893)) (.fork (leaf 0x1e61cc31853) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1d62ec568ab) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1da344668c5)) (.fork (leaf 0x1d61bc3686b) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b632c4d85b)) (.fork (leaf 0x15224444809) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xee15c1b817)) (.fork (leaf 0x1ee2dc53837) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe61ac31823) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1d239c72869)) (.fork (leaf 0x1b62744d893) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be3646b857)) (.fork (leaf 0xfa1ec3983b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x5b036)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x19e31c4784f)) (.fork (leaf 0xe21bc3382f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14e29451883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19e27c4888f) (leaf 0x107607262))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xee19c2b847)) (.fork (leaf 0x17e2ec598ab) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(start h 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17def42a6)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1b617c2d853) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023846c8a1)) (.fork (leaf 0x1a224446889) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021c434851) (leaf 0x12589a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1d236464889)) (.fork (leaf 0x1ce1dc37867) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c23646a8c9)) (.fork (leaf 0xf61ac2d83b) (leaf 0x12c828))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x11620c05803)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1a631c61883)) (.fork (leaf 0xbe15c2781f) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e635c69893)) (.fork (leaf 0x1ea1d439835) (leaf 0x1288a0))) (.fork (.fork (leaf 0xb613425843) (leaf 0x110a1f)) (.fork (leaf 0x1da2b45582d) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf61ac3184b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x15a29416825)) (.fork (leaf 0x1722dc5a839) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 58 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1578fe)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xba16c2681d) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1d639c71863)) (.fork (leaf 0x1aa2d44a893) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x10e1d1)) (.fork (leaf 0xf61cc29833) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d633c6584b)) (.fork (leaf 0x1d21a433829) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1be36c6585b)) (.fork (leaf 0x14624c41803) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x13a2540e815)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ce324638c3)) (.fork (leaf 0xe619c31843) (leaf 0x11a804))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e23a4738e5)) (.fork (leaf 0x17627c4e89b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021e42c839) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xba14426845) (leaf 0x87)) (.fork (leaf 0x1622b454831) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be33c6388f)) (.fork (leaf 0xfa1b42682d) (leaf 0x123816))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e638c59873)) (.fork (leaf 0x14227448821) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1c237c6d89f)) (.fork (leaf 0x10e18d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1722dc1c837)) (.fork (leaf 0x17a2ec5983b) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x184f022aa)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xf616c2581b) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1d6394718c3)) (.fork (leaf 0x16626c49883) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a233c48851)) (.fork (leaf 0x1e61d439853) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d636c668cb)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1021fc3d83f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xe214427811) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ca354628c3)) (.fork (leaf 0x1021842e821) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1422644a889) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b235462895)) (.fork (leaf 0xee1cc2b837) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023f470881)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1be3446788f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x122814))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ee3d479873)) (.fork (leaf 0x1c22844f899) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19a2b44888d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1f22e45b839) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 60 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x2bb)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xc217c2b84f) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1da3a4728c5)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b635469893)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3ec3f87c0f71e43986b076)) (.fork (leaf 0x1d62ec5588b) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1a23344684d)) (.fork (leaf 0xf61b43582b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1be2844f88f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1922a444809) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ce35c678c7)) (.fork (leaf 0xee1a433863) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f23a472869)) (.fork (leaf 0x1762744d81b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe1ec3985b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x73066)) (.fork (leaf 0x1762d4598a3) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1de33c4784f)) (.fork (leaf 0xfe1bc3582f) (leaf 0x124818))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c62cc51883) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x11018f) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762cc5583b) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(start h 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1528f4)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xba16c2981b) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x2023846f8dd)) (.fork (leaf 0x14224447889) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xde19c2782f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1a232462889)) (.fork (leaf 0xde19c31847) (leaf 0xb956b236))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1b627c4d893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1ec3583b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x610a212422843084)) (.fork (leaf 0x1762d459833) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x63e)) (leaf 0x2023045f8b1)) (.fork (leaf 0xfe17c2d857) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x16e2644b893) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e635469893)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023e47a8e9)) (.fork (leaf 0x17a2c4568ab) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf61bc3584b) (leaf 0x120890))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1da3945686d)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x15623445883) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x13e26c0f81b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 57 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(finish h)⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x15687c)) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1e6394718c3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1a233464851)) (.fork (leaf 0xee1cc31833) (leaf 0x12689c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1622a452889) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d21c434867) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ba2744a81d) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ba36c6589b)) (.fork (leaf 0x2022043c861) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xda1341680d)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ca334648c5)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1722844c889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba35462895)) (.fork (leaf 0xee19c2b837) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023c470881)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1de3446784f)) (.fork (leaf 0xfa1b43584d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1822844e899) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19a2744680d) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1722d454839) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1548f8)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e639c728e3)) (.fork (leaf 0x1a22c448889) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1a233c66891)) (.fork (leaf 0x1e61dc3a873) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x102145) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1b633c668cb)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11d80a))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1d638c658ab)) (.fork (leaf 0x13a26c4a88d) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021f43d85d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x18620c21803)) (.fork (leaf 0x1e62dc59893) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1be17c2781f) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1de3a4738c7)) (.fork (leaf 0x114197) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xf21dc39837) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1da2f4588ad) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1be344678c7)) (.fork (leaf 0x1d61ac3184b) (leaf 0xcd593242))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x14227c4e891) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x15a2744688b) (leaf 0x1308b0))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x620bc1682b)) (.fork (leaf 0x1822e45b839) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x18ff1862e)) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1aa2744c895) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe618c29833) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1762b45588b) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d636c6584b)) (.fork (leaf 0xf61bc3686b) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b634c4d85b)) (.fork (leaf 0x13224444809) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x13e25c0f817)) (.fork (leaf 0x16e29c4b837) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe61ac31843) (leaf 0xb5563234))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1d239c728a9)) (.fork (leaf 0x1762744d893) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1ec3985b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x5702e)) (.fork (leaf 0x1622b448831) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1de33c6384f)) (.fork (leaf 0xe21bc3582f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1101a1) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19e2444788b) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xbe15c27847)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(prev h 63 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1538f6)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1b61742d81b) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x2023846c8d1)) (.fork (leaf 0x16224446889) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021c437851) (leaf 0x12581a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d234464889)) (.fork (leaf 0xee1bc33847) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b235c6a859)) (.fork (leaf 0xf61cc2d83b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762dc59893) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1a631461883)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e635c698c3)) (.fork (leaf 0xfa1d439835) (leaf 0x128820))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x10ea1b)) (.fork (leaf 0x15a2ac4682d) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61bc3582b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1be27c4781f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1962ac45883) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x7a0d416825)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 58 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x15787e)) (leaf 0x17a2d45689d)) (.fork (leaf 0xfa1742d84d) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1d639c718a3)) (.fork (leaf 0x1aa2744a893) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x1e61ec39863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1d22e454889) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d21a433849) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1be36c6985b)) (.fork (leaf 0x18622c41803) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x19e324638c3)) (.fork (leaf 0x1c61ac33863) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13e2744d88b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021e434859) (leaf 0xeadce252))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x7)) (.fork (leaf 0x1822c4568a9) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1de37c678c7)) (.fork (leaf 0xe21b42682d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e638c69873)) (.fork (leaf 0x1c22844e891) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x105603262))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1722d41c835)) (.fork (leaf 0x17a2ec598ab) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 93 [94, 89, 85] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1558fa)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1b616c2981b) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e63ac728e3)) (.fork (leaf 0x16625449883) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e234467851)) (.fork (leaf 0x1e61d439863) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ce2dc53827) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d6334658c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1422744a88d) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b23544c859)) (.fork (leaf 0x1021fc3d85f) (leaf 0x12d82a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x19222424809)) (.fork (leaf 0x1ea2d44a835) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ca334628c3)) (.fork (leaf 0x1021842e851) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ee3a473867)) (.fork (leaf 0x1b22644b889) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba3646a895)) (.fork (leaf 0xee1cc33837) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023f47c881)) (.fork (leaf 0x1da2b44682d) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1de37c688cf)) (.fork (leaf 0x1d61ac2582b) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1822844f899) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1c23746a89d)) (.fork (leaf 0x19a2744888d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xde1ac1782b)) (.fork (leaf 0x1722dc4c839) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2b9)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x10815d) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1d2394718c5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1d62ec558a3) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1da3446684d)) (.fork (leaf 0xf61b43584b) (leaf 0xc758730c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17e2844f88f) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x19226444809) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xba16c0e81b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ce35c638c3)) (.fork (leaf 0xde1a433863) (leaf 0x11b806))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be35c63857)) (.fork (leaf 0xfe1ec3986b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x6a054)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1be33c4784f)) (.fork (leaf 0xde1ac3382f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1c62ac51883) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x10d18f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xda1ac2684b)) (.fork (leaf 0x1762cc5589b) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(start h 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17aeee2a4)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1b61742d84b) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x760d419813) (leaf 0x2023846f8d1)) (.fork (leaf 0x1a224447889) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1de1bc2782f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d232462889)) (.fork (leaf 0x1ce19c31847) (leaf 0xba56d236))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf61cc3585b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x640a813024043084)) (.fork (leaf 0x1e62d459893) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x18e31461883)) (.fork (leaf 0xbe16c2781f) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023e4748d9)) (.fork (leaf 0x15a2ac5288d) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61ec3786b) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15623c45883) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1422741081d)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 57 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1887092ac)) (leaf 0x1822f45a89d)) (.fork (leaf 0xc21742d84d) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1aa2644a893) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e234466891)) (.fork (leaf 0xf61cc31853) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1d22a452889) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d636c678cb)) (.fork (leaf 0xf21a433829) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ba2744681d) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x12622c41803) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1722dc53897) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ca354668c5)) (.fork (leaf 0xd619c31843) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b22e44c889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x5)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be33c6588f)) (.fork (leaf 0xda1ac2682d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1422744c821) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fa3746689d)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x131832))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17e2f45d8b3) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 61 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 93 [94, 95, 89] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x181efc2a8)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1b616c2984b) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ce394718a3)) (.fork (leaf 0x12e25449883) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1a233c64851)) (.fork (leaf 0xf61d439853) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x19e3346588b)) (.fork (leaf 0x398370680ce18823026) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1d632c5586b)) (.fork (leaf 0x17a2744d81d) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f23646a899)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1322240c809)) (.fork (leaf 0x1e62ec59893) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ca324628c3)) (.fork (leaf 0x1021842f851) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1422644b889) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ea35469895)) (.fork (leaf 0xfe1dc39857) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17a2b44682d) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1a233c6388f)) (.fork (leaf 0x1d61ec3584b) (leaf 0xce595242))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023c4768d1)) (.fork (leaf 0x1c22844f89d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19a2b44688b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xda1ac1682b)) (.fork (leaf 0x1722dc54839) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 59 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2b5)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xfa1742681d) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1e63ac71863)) (.fork (leaf 0x1aa2d44e895) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ae35469853)) (.fork (leaf 0x1e61cc31833) (leaf 0x12789e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1762b45582b) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1a23346284d)) (.fork (leaf 0xda1ac3184b) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1da3ac668ad)) (.fork (leaf 0x14227c4b88f) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x19224444809) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ce33c638c3)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xb6565234))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1762744d88b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee3646b897)) (.fork (leaf 0xfa1ec3583b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x5d03a)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1de37c6788f)) (.fork (leaf 0xfe1bc35867) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x10210418821) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16629451883) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19e27c4788b) (leaf 0x10760740c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xa213c2684b)) (.fork (leaf 0x17e2ec5989b) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(start h 2 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17e6f52a6)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b617c2d84b) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16228448889) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021c434831) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ce1bc33847) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c23646a899)) (.fork (leaf 0x102a03) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x12620c09803)) (.fork (leaf 0x1762dc59833) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1a632c61883)) (.fork (leaf 0xfe17c2b81f) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1e636c698c3)) (.fork (leaf 0xf21dc39867) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023f4768dd)) (.fork (leaf 0x1622b45288d) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d61ec35863) (leaf 0x121812))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13a2444688b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822e45b8a9) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 58 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x18bf102ae)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ba1742d84d) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1e639c718c3)) (.fork (leaf 0x1aa25449815) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1e61ec39853) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x101147) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1762b4558a3) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d636c658c3)) (.fork (leaf 0x2d03a03c0690cc19024028) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be36c4d85b)) (.fork (leaf 0x18624c41803) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2a0340380600a213826048) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe619c31823) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12a824))) (.fork (.fork (leaf 0xda14426845) (leaf 0x4e01c)) (.fork (leaf 0x1822c456891) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be33c6384f)) (.fork (leaf 0x1da1b42682d) (leaf 0x123896))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1e634c59873)) (.fork (leaf 0x1822844e821) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1c237c6789f)) (.fork (leaf 0x10f18d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x17a2ec5589b) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 62 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(low h 52 [51, 50, 60, 36, 20, 116] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 56, 104] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1857032aa)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d6394718a3)) (.fork (leaf 0x1a626c49883) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1c2344668c9)) (.fork (leaf 0xf61dc39853) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f23dc798e7)) (.fork (leaf 0x10d1a7) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b63346588b)) (.fork (leaf 0xe21a433849) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13a2544681d) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1101d9)) (.fork (leaf 0x1021fc3b86f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xc214426849) (leaf 0xba1340e80d)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ca31461845)) (.fork (leaf 0x1021842c851) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1722644a889) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea3646a895)) (.fork (leaf 0xfe1dc33857) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023e470881)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1be3446784f)) (.fork (leaf 0xe21b43584d) (leaf 0x122894))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1822844f891) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ba3546689d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x1622b41882d)) (.fork (leaf 0x1822e45a8a9) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 60 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2bd)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xc217c2b81f) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1da3a4728a5)) (.fork (leaf 0x10f195) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b635469853)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1101f7)) (.fork (leaf 0x1d62ec5582b) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ba3346284d)) (.fork (leaf 0x1d61ec3686b) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c4781f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x11e23445883) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ce33c63847)) (.fork (leaf 0xd219c31847) (leaf 0xb8569236))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1d239464869)) (.fork (leaf 0x1b62744d81b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee35c63857)) (.fork (leaf 0xfe1ec3983b) (leaf 0x12b826))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x79072)) (.fork (leaf 0x1762d459893) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xde1ac2782f) (leaf 0x124898))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1f23d4798e5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be35c6789f)) (.fork (leaf 0x11318f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xee1cc2b853)) (.fork (leaf 0x1762cc4d83b) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(start h 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x40440e8901287372adc44a873515390e563cb8795034d0e4e5958b8a87231e4c3c881a6871b085415441df83be2dca1c5c66f13f226ea1c4c833066d0e1e4808c4311fd0de65b7881f06910dde4338b0914890dd64a887930cea188a1b7c49717ea12621b5c94f034d0da644a8a9c86c3227454e435d83a215ba1adc2e305650d5e29f8b7e86932dbc4ea867b0d550d161a5834503490d0e31d8b7a86832dcc0b384fb03a90c6e1aa831a867f059c248433d96fe1e1419dcb0f15e50ce615d8209055d0cde0fd82b2866b0acc5f482ac83b307645b94333922624340db43318d5e2dba197c465065b156c29d431d930a0c72193c9cd138a2e2a190c3c10786069218ec989036d0c6e1a781a4862f045c08c81a8862b2fac3ce43138aba14ea188c53b06170ef41dd81a482ff2dec4b4817f12d90a3e497828e86130e441cb81a8860f40cc821425f84be3a1a182c25f1d090c0e12f8e828603097c74041f583ea366217fc1f51b2d0bf60fa8d9485f707d46c942f783ea3642112c2251b150bd61128d8885e708946c342f1844a3612175c2251b0508ae1158d6c85cf08ac6b542dd845635a216dc22b1acd0b661158d6485af002c6ae42d58486341a169c2431a090b3e1218d02858f090c68042c584463392117c22f19a90b0e1178cd2846708cc663424584663312101ccb7048a080c65442c1848a329215ecb690c790ade5b685f885332da42f4429796d2179a14ac9b9189226f2149cb0f0c6e1e72148c097089a0422147c9f1136d0a2e344880e850f2dbc02280e6850b0edc0d242818dbe1b845c5427d81360692131c1bb0c5a24f4311425f9cf6000473e41d583aa2dca12cc109004e043a12aca33146a069a128ccdd19be08d631c8b7a845735840de8d62844b35fc6c0816b96e605ac5be42219ade2f346b841f99b3636740fbc19f16e507d66c681c31b1d03f66a68d4b1a422f1c69140f581ea34da005c00b1a8e34dc0f9800b0472090c6a380fd19ee341c68c800b0486088c6a380fd1a9234bc6988d211a463454682825119e907ce6858bc31a1903f669b8ced176633ba005c25501fa090c684823919f608d4675822f19b607dc0fa81f9044208940f9800b208240fc635400b801631e20f9c1f3190d08961128c908443088464f41f983f232ba0fac1f5197d07de1158ccc81fb090c11c8223045e08cc68e8d1f1a1634346838cf719f233b46738cd5198e03f410181f7194e32a46518c97027a325207eccb701fa32c212ac2430472088c6998d351a42348c1248d191a0e33e4128cce519ba2eb466f42499a4634846858bbd1a1909161228c9303723252122c1f7192d090e67e81c119fd08e6111823519d1088e11c82430446080c0fb8cb9197632cc6538ca91946325c09d8c94848708cc6644239845e335a11ac235046608ac6654235845e3362119ccc10006330a117cccf03763342115c1f5044632f20fac1f903ea32b20fcc22103f23272110c2250442323a112c225045640fc81e8c688457002c63b422583e63212111c1f5040632aa0fac1f903ea326a0fcc22103f23232110c221044640f481d8c668447002c63a422183e6320a101c1f503ee32620fac1f903ea322a0fcc1f9040640ec81c8c648407002c63941f983e632020fbc1f5191207dc0fc9037206a31820fcc00b18dd07de0f98c7c83eb07d40fb9039206e318a0fbc00b18e107d663f81f396d631ea005cb6718d900260048c0f001507be0048c0d001507460048c0b0015073e0048c09001507260048c030015001e0048bf1001500160028b9b000d070e0028b99000d07060028b97000d000e0028b95000d00060008b93000506f60008b91000506ee0008b8f000506e60008b8d000506de5b68b69170d06a65b58b671709069e5b48b6d170506965b38b6b1701068e5a2800a832b2234003418f9112001a0c6c887000d05fe442800682fb220c003417b8e56001a0bcc729000d05de393800682eb1c8c00341738df6000a0b8c663000d05be330800682db197c00341698cba001a0acc61f0005055e309800682ab1834003414f8c16001a0a5c609000d05263028006828b180c00341438c02001a0a0c5c7000504fe2e28002827b1704001413b8b7e000a09cc0070b7a001209bc0070b72001209ac0070b6a0012099c0070b660012098c0030b620002097c0030b5e0002094c0030b5a0002093c0030b560002092c0030b520002090c0030b4e0002083c599001104162b6800882070d0c00241018682001207fc33f000903ee19e800481f30cec00240f78672001206dc3370009036619a8004818b0ccc00240ad86620012055c309000102a60bf8004814f05f400240a582f60012051c179000902860bb8004813f05cc002409d82e2001204dc1430001021e09e8000810b04ec0004083815a0012040c0ab000901ce054800480e3029c002406d814a0012035c0a3000901a6050800480cf027c0024065813a0012031c09b00090186036800480bf01ac002405d80d2001202dc0650009012e03180048053017c002402780ba0012012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x111a2a0c1bb012a01d2206c1bb081914fe0de819702c6051a1d3c1bb074d0dd60dd83748a7b0aec19b432f865e2dfa29dc3e917ea0faa29bc68b0efe098a29ac07100c60f9a298c06501020f9a296c3ed17620f9a292c9b9184a27020d8c2ab17b20aba0d7cb71035e2f2c0d8452396fe150c600853e8a432dfc2a28be90a7d02be0e080ae8a3b150c5bf451b8a762dfa248c49116f9144e3e08b74800f001c42245118002214a0f7c1ef0b2d03ae0758b6e8a1f1aac5b7450d8d5a2dba285c96b16f50c36000830c8a1325b45bd45078006185227fc8cd16f113e60de814689ef06ec03a40ef81de2dba073c0e716dd03a60748b6e81db03b45b7437d86fa2de2279c1b90055076e0ed8b7286f70dec5bc44f189262df224dc49b16f9126624c8b7c892f125c5be4181838606020e7c1cf0a21075e0eb8b72836b06d45b844e9835e2dc2037c00300dd06ae0d58b70836706cc5b844e5837a1bfa134c26916e909ae1358b7484cf099c5ba42f9800e0be2136c26d16e90e161c28b7887070e0c5bc44e38eca2dc2270c75f16e1137e4628b7889b707bc5a844d991922de225fcaf916fd12965788b7e893f2bec5bf42dd95ee2dfa167caf316fd08ce29e8b7e83e706ec311400980121682022c49f094a2e22021c04500862de42f28b7081730b7405c8d551a9a352c0f980b91aaa03f46a58d4d1aae1b6469b8d3b1a4e08cc68580d11a1907ce08f8b6e817312fc1678d3703e6136425f80b9046634a468782c708b60944161824508fa0b046508ba11945136625f8b6f1a46349c05c823283e7348469381f3046502e668580b91a19135e0fd82e1056906b60d68b7089ab273c33d829489a72df42b18b7d02ce0882266c0cd01920692265cb6f103218dc19844c985d2014408444c58012160c2d044c396de02dc08e80e888fb11f465a42cf859e34fa235c46b200d13062359004897f0b3c6a0425184a2338222dc45b19e10dfe5bc803f00c20dfa25ecb75012e0ba413244bb918e2de21ccceef07323bc225ace230f9a3892259cf4113163d0a258ce230fa63892257c24308a21b3408544a384b206a207bcb7906fa03dc1bf449d9cc2090c72f44959c6238cc7118e251c2e2fb4707448f9dde2454778448d8f722dd21c0c38116f103965b780e7176e0392244c3290935121e0b38498890b2ac42274455866611540db4481819e162c15a41dd83ba2dca23fc98713062e2a196c32d16fd10c631b863b05df2dbc0778b9f01d50b5e2b1826485a7175c46242c58e621ce40d34249969617b2121c2ef16e508e610f821d034900c60188b7e8457064c155422582a6095a111c73b0e7a069a110c503086107d60dc85cc82a7054c3888b7082272de444a8aaf119903d649e8939034d03ce0868bb10225035e4dd8c4f136d002e110847f03ea08941178d7d04560b4c162800b044608e41218d5d1a96357c685824901e634346858d4d1a96337466f80d70d222dba079cce519f203d46858d4b01e633b207acd0719ea341468d8d2f01ea350a162c2c51a2a0b5c07e8d2a85a70b5c07e82d31a5e35140058d5e88ff07e46d342219b7636e423f8da9044236aa23fc22f1af20bd417f82e783f23692117c2e708fe0b3c6a2822f05a634c223fcd5b059e34fc69b8d591a9a2f246a542cf845e34b469582490467080c688422f84060b1468b4203859e11fc240822f046611f4101448184a2338a23fc45b19e511f66588059196511ee73680071cdd11e675480051d5511de75b88b31d7111d67bb84511ee911ce2398fd915823f5a239cb7908e63f5c5618fd888e72dc47eb84ef1fb111ae8018427200111a681181ef20490b56815800920590b4e1628d1b05aa116c11c8cf6858b0b4c2348251058911a622d8cf484a333741288b6f00fe337a231ce9d16fa0cac74d446180fa2dec4e78b6e84cb09945ba445f86d6069c45189b688bb05740f181dc83b32dcc0f3804d03b1116e676809919dd11665bc889f13aa17544624457836e07040d4445590c22332229c7c90f8e0cca227caa118962a6a225c6310f39111e33585d30b99110e4a1862b0c4510f67dd84a31f7910ee5248c3d149510e64b38b7a87c30eb41d181a887672dd41f0808f03510a161d9828484df09bc5ba44338a822dfa06cc3e301b20fa2218c329092110be50e8a1f034d10a63b08b70884f2c342a68b7e882b07f40ff81a488270c5c01e80e888232dc40a881e3036510360ff80748807229445581a680b301645b943fd817602fc0d243fb88ea11cc0d243f596f6219c4e5893b16120fba1f9cb7b12da30f44b743ef92d22dea1f0c26504d602741efc27703510f764ca899b036d096e557889b1535095e12b8bab04b50f6e171818506690f6624d8bd109290f5e4f589f717150dae4a8836a87ab375c6f643d39c4609ec71243d193f2270a1e6c97116f50e4e591839283bf2dcc0ef8bd103b10f2e2798b8887933fac0e78fec878f0b7c1c64389903e0b7c1c443bf9e263ca20e4cf8103923e0a156d00d05590ec6171810c875f119429d43ab8f862dd20e8c1d1202d0ab60e890148067227446240318a8a2f9429d402f855a2f8c154402d805a2dbc0188b7913aa00bc5b88033156e0ebc01883ab16f10ebe44e88c48757219c5bd417596e21d840ba875e874f19a4311439d96f2231462188c283a3)) (q (ReplayFast.packedGroup 6 0x80c07e82508d330c1c02182448d2b3b3c77146939ba21db46e9429390560a4a348cfbb15023ef2025c0eb0096039a347cdd103d6374a1ffcf4107fe3d0a342cf9d1f5d1a063ed81b68cff15942ac82dc8cfb37e470041cf89ea073a338ce230fb638921eecf4107ba3d0a335cab7153505be1e6816f07dd0d7e192849086b3216428842138a0a2dca108c35f06b20692103c21104260692102c205040e0692057c08b015d19a602681d68ccf286c557870d06ed197e3e2865e8cc7198c5be411396f2219c08946658c5a069a1a1c3430c6e039a331c32507b1198617181088cbf1f2c5c5465d9e723d3a03bc07709ed196e74486391d1519660ce82a8871b0b841c6414f89c2053c2714657858a2a6a17fcfe10a0a3f8a173c475060a074423e82e7055a0bfa32ac2bf07b5194e43a885b143a1442328c7c9036d193e7008e168c9712ec61c84d88c8f18b40f9464582060f62320cb79066606dc4318112885318a40f94177948a05dc52641578bba12ec0ab842882ab137c0aa84fe8c7b2dec4338b1d07dd18ee5ba856302ce12f2318cb6f0da218c419840bd817a03040d2463990d22dea319cac9154e2a8a317cb7909ce01041be426b84d22f3c1354627817a03042e84625843608642dd46238e1a2a045214621842a17e230fc32b12fe0f8a30ec5d503e9186e5ba827502b609ba30cc85710d6144230bc445016e109230ac2df0569184e399872f034d18460d284150c11183e51b8b7f08e311c45be460d943600c42ac8b7c8c1705340b184f88bc32dbc05e85e0876f0edc05e840c8c1305340c184f88c0f2dd413b808f04d118165bd862d163a16b2301cb1d10ce291a2d6cb7b10ce16b20c6ca4b031a2912300c85b0a2117fe40b85fd8e6a203a22ac45516f117e606185c48beb2c2c1674235846a2dba2f8cb7103ce00fc0d7426f96ea09b45da826e8bdb00d4060818709e517ae192830c810b021c042851a8bd3203c10a883b16e9179e5bf855d0a36179610d8219034917865b782c900f6039a2edc16109f11746237846d034906ae0d58bd3035917360da85cb83c6079c0d445c9819e111421245c78e6a2adc22745c585be0afc0c282b487b30f645be440d812a01ec20644858e6a12122e1cb71059205340d645c196fe2c2450d82ce8b7f00dc0d084f28b7b1a040f945bb86c60d940d245b9944628940d345b7944616d643a85108b6722c44db45b193a22dea2d7cf511e6a3c5c79045ad96f6272c1f745ab9e3a3cda2d4cf1d1e61169e77a8f0a8b4b3b2c76f42f19d963b92161c2c305e1168e7148e3e8b4338a472244c1875a384a23dcdfd1c2511e66fe8e1885ef0bdc6f641f983f2372223bcdaf1b9111ce0fc8dc288d736bc6e1446988ae11ec7204457882611e47154413875a11dc70a43ad875a11cc6ff43ad85ee11a46f742f785d60bdc6ec42eb83f20bac6e241f985b207e46d84053803a006c5b780b7082500ae007800d0372014c1a2802a87470eb448b891d0746115a231cb4d167d116e5a685fc8407080c2604251840634ec12884631aa50b6610182d908b634f21e4c3c908d511d623a846a8b3f3ee47e4459d9f6e3f222cdcfb71f8d16667cb8fa68b2f3e5c7d245959eca0c0a2c9cf3f1ea9164679e8f548b1f3cfc7a945859e7a3d4a2c0cf131e5515ee7758f008af33bb478045719dd63c0a2b7ceed1e0515b617e8ed684bf392c12f456b9c9a097a2b4ce211c69159e70f8e348ac3388471b455f9bea3822005c00b1bc9155e0058de2898334ec16c42038982080c68944c19a1e34a216ad01b05a90bfe80c82d485eb406c80f42e7a032407a05cc0b91b990b0605c8dca801702e40058dce845f0b046d940b989820b9c17f82f5017208bc6bd44c1858236da24ec2c11b690b5680e82d483a3403c0e8446b9ffa11aa23ecff909810f267ea83c888eb3f4c1e443059f9e0c12181cf7306050c067b8830083933dbc0e484751ef507260e48f8685fb3a5c17e42fb9d2a0bea179ce9305e50bc674782f084bf397412f42db9cb60b6a163ce59058d0b0e72a82c288f7389c23cce1108ef37ec239cdeb08d3375417bcdc105d707e46d642d99aa209420fcc46303f20bdc1758d731a9e0b620fcc1f91b3d118e69c845b9a1e3492122cca304890c1e650824485ab0c1c16a846920510b5616a9030860f0c1c22d8469204d116e16a902e87930f247f484731fbd0f261e48ff2860b0c147f384731fb90c161e48ff086070c0c23a8f7e860707247c54301860211d47be430183923e2217ec2fd0602118c753430188f23ad217ec4771d850bee17d82fd08c63a9217ec4791d650bee23b8ec085e70bcc17d84631d450bee23c8eb085e711dc75f42f185e20bcc2318ea085e711e475742f188ee3af212fc25f05e2127473542f188f639e216dc30505b6127473442db88f639da163c303058e127473342c788f639d2161c3010586127473242c388f639ca160c2c105fa02e46bb82f2858307e46d1425184a20bec17882db1ae909460fc8da0848b0b1c22d825105860914160847c8aa717840218b6e8a9b3dac7b489d116f5111e1628403034e17dc223431196fe15641884147837a06640b081468a8f06ec31386228a8b06ec317862280eb06ec03d807486d32adc1b4448996fa15642444091837602c40488074888706ec22145438372) (ReplayFast.packedGroup 6 0xbee17d865b05fa3b62168c2fb1da9035617d8ed281a7034c06a42cd859a2dc4168883316dd1a7634e8b7c8bd31e0c39a88170bd10c8e00a83228df304bc3ea46538b1a0aec061819d0c291836307860c8c9724cc3f14621876a1ef230fc1990df1182e44d86528b7f159430f45bd8b1618822dbc94b0b6d14263bf862d0b7913f60c1860a89530d542df448796fa156c243403580a200d217fc91707c2247417f443d9f763ef421e84a8898b14245bd44938c962de2172c4fd05ca1312062cb7d018a040424942bd80fe0af223bc45708ed1ebe3bc87ae8ffb22c445781a68fef219c55784de8feb2c240c647f1961e0b723f7c781059d1fb65848b7e8fd7219c58e89728fd3219c5bc43019ec20c0219ecb7f146a0cf202ac05509e50c8e2e8832281ab03540d2417d82fa06da3f3cb710ba61c723f2c70909c91f8e587877b0eb11f862c584988b9f173c0fa47af8c5a1eba2cbc0c701960692088c10f174a044224ec49d0b2d00d6059818700691186010801f18021f3414a85b108c22dec4e78b6f057602d418b80ea8fbf2dbc03e82ee8e333d2c0e4c7191eba0722135c26b16e91f7639a881f101e1b9e3c58789034d05e60bc81b6815f008400f801907be02ba2cfcf991f3a3ed42cf847503a21ae4156847d0dce0c123edc7cd052a272c5bd44db962e136a3ecc8a709311f5621787d390ba14423e8c48f16f11f3e7778bfd1de11f3649f8b7a8f97035c5bd47c3915e088a3e0c9f9139e270a0d9cb71036a2e8c0d947bf85c2043a076c0ed16dd1ef65bd893f09a91eee07f81a88f732dd470684b51c2e38b22a6cb6f1a46153222ec45d16e51ed6040853a8933270461089b6815f0c5c05743df84ea0f7a06dc49101b612623d9c9451292069a3d7c9490c9a07ca258ce231c4a12c43ee8b8a8f5b046c08e8045062d125671984951c1a385a3d5c2b117720aa236bc93b0dad1ea62e981f484a3094433881b6895312a45c447a792761e964e789b88f3738ec153479996e20afc2744791812613da3c7c0b1016606921bfc0f706fe06a23b8cf4f1f863d847d983010edf1c5c7d0476b90362aec26d476796fa13ec248476596fa13ec24c44ab89562df23b1c68d0d16069a3b0c109176e042a3afc15314851d763c6875996622bf21f3c3e917e60f9a11ac8190c6e143a03fc07f0469000e358800303511d363a68b728eaf000c1fc81a88eab01040d6475182c612423a7cb7b10ba2c241e6426996ea09b45d7826883b72dcc0ed8ba503b9180644c86008e9b01343a4c2e903a90de65b785df06f11cde33d811916dd0436086806502111cb6394825901b206a2395cedb1df23bec2478ec70b49063e27f8155031e06da394c117011a043a035c0e700d603a2393cb7f042a0c4a392c09707c51c8e4ea89ba8e43046c08e8b888e3f040c0d4471d96e21c3c55884e08b2b229c200454d8d5a0b62200c9f90d1226da183c5b108a210044e042ff838606da117c3071b7e2dcc5b88dab0d1e08bc6e38dda85cf0bfc173449d8a9a16520e4c54d0391115e183849c8587196c16142f38cb60bca122c307048a115c72242fb8cb60bea2b6c65b0ad90b0618382c08e370c1c11741f9848a0c1c0fc40b9860e02e2260c307048a1302209c307048a104a239c245060e11ca234c307048a11a234cc245060e115c71f42f7860e091417b42eb860e091417542d9860e091416c40fd860e091407e43ad860e09141d68e188abf002c2af447585fe11d21e4c2ff07910c1617f83048b331a642cc45978d32165a180c54d06010c0e2a68f6706051c6634c8f928e2f1a647ca47158ce619dc0d3416582ca13e2388c68312a226da385c1a5050a1c1619283e280b706b402d81b28e07065c0cd81a480972dbc216804a8e03059c13646ff85622f1415946fd87a638c2195c32b16f903b60768b9d01d514262858c390a111bee4a08943034d1be627d816303a91bde05b810e87473bbc1d18ef08deb388c1468e248de70d341a981a48de31e345ba46ef857606c236ccd4d0db2352a376cb750ac6059c13346eb8b1a26f2374c19d05be0ac2373cfc51f563eba372cb710ba620ac27042af85c202d415746e3848a0c1c6df82f68dc3273c33c89b88dbf0b2407346dd93e2270a36dc89f0daf272c4dc46d596de03a45d580ec8da701f413b825c8da32dcc16f816703b9085e3bd878116ea085c16f82b28d9b0e647718ec51d9d1b260e8847d055a1ae2360c0c30576162c0d846bf895a2df235bcaaf1545155e42e8a4480170c1c2ab86bf1b7a1af435b800a8d7f0b0400546bd8d1e36a234ccf8d0c1e3e3a183cd6f02a635c217fcb7d05fe2dca122c699048a154c183469996e21af4122869916de178c18346bd96f20c1c02382448d73408416a46b7845e02e2359c6830c9207ca110c22116f91ac65408a7f036d141628284fb153919560ce819f153514d605a86548a6314d429880ee8d5f141427d8aa28d5b353408f8d4a8d571a0c34381a68093286c57e4035806a13ca016c02d009213ca25dc4fb09b90e9e32483a6805f0674171802e82fb12ec0be84de8d4f2dcc02a8b730a06059c0cd81d486470c8c1864089807213ca03bc08900ed1a9636e86db17151a762488499063e029c0d4465985be196234dcdd103e2374a128ce230fae3892101cdbf08d506060ae818081fb))) (q (q (ReplayFast.packedGroup 6 0x25c26442cb87062de20f7c2cb03dd0e1606982b487070e145d1838288d311a416140c98192024c08448cb85720824465490386560f8a42dc2b910b524065be84fb16e523fe7dd88a91f7923f63b1828e91f71a244fc88e491eb023408844a980a202cc25445ef841a182222dc45b0bdd00ae01b802a884b0ed421680c3084923be04b876091cf27c445389c089af02d415d84d691cb272c44e89c291bf16942d348d9876a10b42e447ef931213121becb79085a0df230dcb7f161e1fba1d9c61b076520de41b8b748c2f0ed421686168bfb1e342fe417596e2177c55b817486270ed4189443990ce10e2326c78b0c99191e04c8646900f0ed4403438d8cf60e320a5c14b066113ce45b805116f22abc44a84f291af08e428d48d1939e143a466c4030b691936326880a91970b8c24045b590ba28742da463d90ba16d22f1c6370c7913ce04484f316f2178c4ef886709bd23261ff81a9118f3d041fc8f4290ef2abc44a8aa490e3083443847c7925e1f1a3abcf411e860ffc3ab83dc8be7219c1f742899c460a2471245cf8be6088c2e781a690e3053427c4821876a00c23e0c1c1036d1ae645387c0874f1de41d3447d925e27c44df42ad88fa0ab224ac4950d71167e24a859e8dc721dc43886e285cf125417345a79042169a122c87110ee09122c0c8210b010efe41083be83f321c40fc44c190e221dc260441390e221dc209447390e211ca234c87110ee11a234cc87110ee1a62175c87105d503f643880fc87ab21dc1ea43ad90ee21c41d6455f90ee157a005c877001637d470541d1892a0742156c495055923164108f0e918721dc6f948c190ee37c245fc8211e2122d620186f88c7b277c31e47c7914e22d2328c7c70ca122f64e7867b137122ee01c802a917300e406648b78072033245ac9cf0cf61b72364c67b101d18be5bc842d0c5d0f2624a83c90d9122b61e98e0c915312ac0e086b091372dfc018820d06151d7e0a98a4718b21d7a44bce2f1bf211ea448cab10e6a2a6a3aacaaf16f213bc558875516e1223e5848b7a911b2dfc49d85c08ecf158c3b3488b914e26ea17bc87710e211cc1ea86bd05ed16862d082c691132dfc58587ee910f2abc50d8a9a910b040c441c0a90351220641d805d8eea17fa013c02700ba077a02fc08100be1eea137cb7502ce09ba43fc0a7014606d243ecb7f12761fc2378c5590ac61bc45bf487b8f9e3b6a24acb7d20121594805428d9c3a1252144c28d051206a243cc18b16e521de6f3820b1bd11bf65ba8e0f1c361bf243ac76f1f65168e45188a9034d154e2d182c2808f154c0238b708da70b2436948738aba12f22a6c6fb16f50b6643882d90a9921c668580d11a19152e7018e170a9521be07a8524906f025c41b486d81aa3b9a435c89b1142069a434c09507c51b665578a4c85b30b6407e86d91a6d218e0ce861490c3162c3de475196fa174419487508a7f174429f422b8572082411543758132025c1ba8b748e4b158c39243e19dde0f84778485f858e38b472142ff9dde0bfc778440b81a216c42058294814b02940d4485b8412162c32b433785720cda42cc85909491bfe17082cd83f61bfa163c2cd058d0b0e16682c285b70b3416d456b859a15aa12fc2cd04bd2166619849e8f8319bc3e044ef958213bc5bc485785be0aa2066c0cd00a213ca42acb7d0652122404f849090a7082415d86568dd31624374485186160d5a3dfc0970f7d05ee0c6817b036d1d664a38758909f0fb403483e2909b0ae430a433b96fe24ec19d484b96fe251c25248498cda206440746bf943e1f9203ac20f077a024c03a46b99e423cec2c9849d0b3611d40e886b9055a11f41828fc31f661dbc1808f4f0b5e19f62598f2c8bbb38c424a84b50cf9124e50f848488ab015c079433396f20ccc22a85dd092512ae25586bf0351211e2d8842d137224ec5bd46e98dd22ee432c47739ba21dcc6e948459dde2474778454b87a638b2001c6bf000505e60a7817909c507be2a581ee9087272c44989c0908300140db40038956000a078c07d01e120fe04f849a815f01f4057483785c209923b3cb7d02ce1d9a419c27904e62e22418c21310250f1e0cf83c682bf2dd413a815f04d120be3c28787034d20b65b782bb10572dbc08b87de9053227436b48278d16088a147c8a7051d13be2778ab116e120965b982df033a0d02411c097088a0f8a3c1cb7f14361e0a166ce51059a393a05cc0b91b7e371a410cf071e0a24fc5bd421384262df230ec6770c39098e33a8262903b0c64186481596e2205c38e481396fa156c19f480d83d207945c4439594360e5457e480b8c5607ca404caa3185e2a6212cc44504b11e9607a87a4900f1f343d28b7a900b216407a85108c2b07ec30a45fd907619b42fe48038cda203a3f1c2bb07fa0aaa38bc1f50c3a1c5a3eac93b16f5150e09385428f7b0aec06182aa82fb1bec37c416982d205f23c1c93b08e1150e16285428e2f011c5bc4391915e22c41c8465785562efc158447196120c0a110cb7d0ab211c411045699562195a2b0c5690ac2388c7128e1b1c1e2fb4706465b961629122ccc9cb1276270a286c8b1153505a628681690a1d128e15d820905690c0e5bf82cf186e127a142c285088a036425142f386061662163c2c705e50b061608dde817302e46f045998e2e166217ec7171f45) (ReplayFast.packedGroup 6 0x6460c88704807700ec08c81e7009a01ba36ec9cb0db9024603d8090916f1c2441145c386a622da0c1cb710306170a426c18510991a660c3818303490b0e34c82c2916f061c45b48b9893a3d3c48248b58eea203a455c26500ce09b21cfce2d0b410b1e1cf83de848b09141634873842a0b842404235846a2dba411caaf10ce2912166c2b905991f664f887d885630ae410482b0855721e4155482187aa11e23f0c9f1114e1f82405c9cb113a2702274c4c90b2508be11788c0899b3bec46244c9955e1cec39e886b09d10d1e2c58346843715641da8823064a111404b88730432086c26684c90e151f3e39e88b504451eee767833680c301841f64795863e14b23b7c31f03511d5e44e872b94361ada094c129123d1c1606588ba8dff27144f589c08a1f0b8c15a45098c9214221acc73b044621ac1ac4381812e0ba43b0403980720e02220c8a70b251096453859285fb0bf47d9434788820d1c21242b780b20ada0a5c14b0a1d15462a883568d232dcc6df868f082519d66d58b710bdf2dcc6df868f124113ce46287cf0e5505ce5be817316ea2dcc2f78be1012e13ca2f7cb7d16e605cc31d44f385d21bb219bcee3124d079630786b682e705cc19b81e48957081415a43e3912e0f4c71643378426286c44a86b683cb0cdc0b98b7d04260f8c279817316e2084c255887903c913ce1d885ae89572dfc5be8173066e0f8c5b88213155e12ac2d783b516e62f4443888951546164c50e873d0cea06ec20f85eb034a00d42798b6e8b5f2abc215889d0d161a34274c42f154512ae068842b076a10742f58b7317a221c4266442b939622744dc43e38426183c557889d15450cde19b8b71030a2dca1aec44512390cde19b835c87632dfc2ac882086bb2dc415c87830412195a19bc78316e205cc44e89cb0572162c4dc80d107b62dca0f2c89d0b25071e72382da835b3eec2558fbc82e705cc5be85c108e2082c31d8b7282e705cc5bc8b710426229c2c98879035a0d740d68445035a0cdc1098b7116fa229c2c9873d10f22dcc5e8855916f2079400086f9065624b40e388b709d217bc0d241e583ca1cec43c8bd104461c540dd81c707c50d765b78041085a0df42e185e10de507965ba82010c75071e5e883530de613a42f741ad866e084c5b88b7d02e6229c2c98b7316f221e42f888bd16de0b240208411035e06b40e38451136e20020e3c1c7038a2de445e8b6f00821654109859310f214043b0808d035207945b782c90ab202d4104880107620ad44dc811d0aea16c4406804501ca15241fb823706b907be2b9842b03dd13a62ac8483125a17421f1c1bb0ab21e2c40588b7013217442f7870a86fb2de4020837c82e70cdc10984ef07c62dc4109817310f2229c2c943e396fe170450d87970f2a100c551417396fa2de419b84e90dc213a45be8b7116f213bc19b821316de229c5518a9d0c1e05cc50e873d04461c545b98bd10dfe06ec1da85590dce202c04c844507c60c94348820d0de616ba348c4fd0de61a4237fcb75040221ca370cb71076a13bc1098b730e0a084c5b88b73076a13bc45288ab116619d437085eb0dfe08342d7470595462a743078a1d0e7a088c0dd8705041a1bcc2f585ae8e0b0ed427e86f30bd61bfe27786750dc206ec27e803503491b860dd80350ba11a46277867516e613f42d74675844610bc55045af837622e40d244e996e213bc19b8b7d042613542ca88a716de2a8c54e860f02e6287439e82230ec62dcc0dd80d7137211442d885af040224ac04b82e909d201443b045af96f22dc45d18b6f0592039403f845103762dd437381f3013216bc106822909d206cc02881c50ec116be2288b7116de13f4274805101661982274c559034a0c2c382433796e2084c453833710f2164a19bc6750b5e2de45b8833700820ae427485c1041602d415981c516e519d65b888a7042619d443c85928ceb082419b85af16f22dc402082b909d202d415981c516e5018642780610f7516be10984ef0b5e2dc427782130cea21e44538a9c8ceb08245b88337057202d415982e316e516be5bf8a1b114e2a8a2cfcddb1181164e54e8c5915310cde5b88337030a2dca19bcb6f16e20ae42c982130dfe229c4e786e11372034433a82e1066e21e42178a988b272dd42cf847116e2084c1da858b0c1a164c43c88a71531167e5ba847116de2dc415c890b16e5164e2c5820916e20ae432b447196fe286c2384323868a0c8a256cf991e5a3ce42c9849d1e4216bc79a83011f3212543b78fbb1f7a1a442cf84ad0eae1c62496c3bd123924ae0a6816490d30ef44344929811e09c23bcc62d0ef10c8e18583230349249e77c88c4924b2dfc5878787059d1e66020879885230ba4148464381a220a22a3c6430a8d248e4e5876305290e7e1cf8832924311ac1ea420f841a083c0d2491f8cea1e923bcc7790d6510d621a82ca923b024c1f143a397c2099a173cf2d07461d5c77e8585117e1274792859b1e720b9a48dc3d51c05246606c83de8b4f0f5423d42ff8b4a0bfc2d3490f9df2231479045f3961217ca486cb71057206140d9400585120014128490b939e0a5406883da912f380c44b42e78ee20b9a44bce0d0f72385c44b49099c860b1a2a0c3ed109e1c7a03cc0950a82036403c81a8920b0c042cd876f1f663f0c18283c8905f2dfc417833a8707)) (q (ReplayFast.packedGroup 6 0x1eee2a083d888cf2df419284670c51123e5bc8ec5091e1eea392c3250e490f2618283c8918b2dfc49d82ce91872ac454d46658e1219922a5c54b05b5230608b88f4917f06942dd80cc915b34dc35684729147183c41141e588ca0792302cb7b127a1812440cb7f06d60b3a34dc881030a2dc20f6cdd11ba62dcc34d81ec8d8b026436281088b431e3425244db84161bba157c2bb03f60aba209c2951382228c3b143e39a462dbc69b86ad03a50f564e684da848b0b6422b8dc70b3e11ac1ea83e31bf2104c12288ad0b41227e344889e91772de455f84de86af156c1ab48b596fe2c2445a46dd91261b7216bcb7502ce0b5a45ac5b9059d1076497841c84530b8c114489f907622d244dc689110104be5b782c9025d0bb604a884480130bb40044871901a0772271c8170e1e138a0abc15716f111fe41a847e8dcb1b940d3486982f2292a430cb7f0f020cea401c81f1005216e1748b748ecb2df40b387648fe306742c684dc83db07b40d447af81f602b427844fd96fe1e043f842d396f2227c169437193f2168c06b430983520c24027838e83431a2c3d741998342066204fc09f014e076a1b6c36d06e21b520adc15b04e1083610684fc90ab080c35e859e90a72df42ac88548a231a34345876301ea1ff4288472d80ae0ba4396485196f20e3c449891509fd212603e80ee908b2dd42ad816704c91c065ba855b0e01080e23b82030ef11f962ae88508e1b162405a870c8a7f2df42ac853e8f931e342dc85ae8e5b1134477419983320692386c19d05c6128a35fcb1d0e121f9431b881902d60c541364571816e0ba404b84450e59152e33a854a84a33b6c2bd85711dde3bc44228ee7122e035412886739c5a0b6a2a8cb1d0e1219cc35f444b8f92112a2a4c5490aa1116e22d82b6826b04d438685ec89eb2abc44a8aa282b32dbc33b84f4827b056409e842e8fdf24e449e87e9844610922c0cefd0b011cae44a872a8fc7123c76347e181fa0b6469b838b1a451e660f181b28c571e645b844df8fd2137a1f7c867119d0f761a88616826704cc1ee439d96f2277c2ea839c80732de41a5803885ab18ac584886713be0fba102c2050fc507460e882d48f7b227454e47b990321b223cfcb1d0c6a1fba0c7c16f031e0f321e8c68907a11e46104830d816a0c32166c2df05991dbe1688ee68eb30c2c3c8463d983a0eaa158c709148908ae0c9822b177e0ac205ec901017918be5bc83510c5d189e068882a8bdb1dd4328879c81a7034c42645b58aba21a2287c2090572165c28745af96121d622b5c55911360c4228ec7b9121113d65b789df0baa08d2245cc05046512061a683530f3d110650e863c86fb0b2411680e4861b0afc0c2850e858703f423542ab9dfa22120b9c3b50bd9041e190832c817b05cc10980bd020e225416184e8825f010421680e6820f2dc408382130b6a02f4097856b10f222542c9412f8b5e22742c9887910a502f62da821316fa05cc5b88b7905561f8405e8b0914361d742208b7317a204bc1be84ef114e2a8a05ec173042616d415587bd0fc21dbc5be8107017908a611c8480817b06ec5bc8b71091621e45b984f50a022f4411480c10c4e21c405e83210de60c32245c21308490c36186848b006108a65b881ef059206ec216804101d208a439085c30a9e152419085d1041a14723f0c2ab042605cc147868b0f790aae1048b710b6a0afc1098107114e02d415585928edf1dbc3e381728f7b2264220476f8b6a084c0b9810716e208243ec87bd10f2229c2c946e18eea21222f6c5590a3516d62da8b6f0f8e05ca2e6c185119516d62da8b710426216c43c88a70b2516d65b787d902e5041e2638106886b1dbc296441d93e2210a1f1cdf91c0211e41f143a59e763d3a1cac44503890d863b186dc838b025c0884107820e1f840b98213038a132444a82c38d161b720e9cdf90826154c45682c2838b084c5578360825f2dd42da8b72820f21845b78b790fc205cc5be810716e20b2445d873b10f22dcc5e884f5113206ec09788fd0ae630040e2886116de2de40b987e111761cec5be8b7316e2226409788fd180215cc27a8bd110f21cf4083839504521074370837c838b2dd42ad85b5040210d413681c503a606cc2f6814d0ba217ac0d2422996de10b40dd8b710592010403580e70daa1c842e185d110e20e9437981a5045220742e6443596f20b1c21a88329177084c21243a58a9e152429142c790660e9416348998e76233411148618fc21f1c0b945b591660d4c1a685b5044606ec3cfc5d10c2119ce3cf879c8c9b19cc326439596122cc41ca47e182e62dc43f08b6f0a6a2dca001cfbb00063ef23a8cb310091173e33b81210b9d14fe009800f0ea105f610e80130a7d04c6093813102f9201644c8131100917f640f85fc82530484094456b8412218217dc56b05f5097e12f82fa8adb15ac2b642f584be15b20e8c1d105e9160645f8580912f22fc7934885917e3c92160c2c1118502e605c88c285b7392416d47799bba23023b3c56516f9086e10d8b748df3162c46c45f38be62dea329c93b0d7118f6498863c871b03441c646298ece2df22a1c1210a85178e09386f889db07ec32943a7927a1de20f7c4ed03dd02ce31483a6805702cc01540b18bc62dea03ac0b100e90dbe1b78b7c8c3f187c5b94705810622122a5c54b112d) (ReplayFast.packedGroup 6 0x2c2c50d870f104513de2eb88ba80ab02fc01b805489bf1a4c3e081ec89b3082436041f380fe15340f944d1929e25441b582c50a1912fe45788b1105d0ace0fb873516e60b7c159417d943605f225bcb71030a18aa255c0a502ba06a2246c9f1125e202a0becb0b02f9122e217887689072b24568865e88830134079419388822dec0c98b7508e219ec3868b6e89030d443f844418cf62dbc3868b7b12762dfa20fcabf0cb50e3615c84aa832707ec346868b03261ffc20f8b7a832703440c985890b8a0e345b7441f96fe24ec45a441796f2272c26f418d8e1e2ac40c643a3816e1b52132c3a304c91056452844088232dfc2458432881f05ac0b3848c87eb2dc430984e087d327e41f443d196fe11942c383b0878f2de426c84fe86fb0f4c3388b7485830b046e880b90e3636ac6d48bdf1ba50de65be856516790a5e5bc8047052d0a665b7804305310d963be86be85ab250c16a43638eee154204dc7c301350d860c2850e80ab004402a433f833222fa0abc15716e104e63f28b7e826b04e409a42d786fa2dba142c56b16fd09664a38750847b049c2e742318242187210cc92f0db9081e2a48b7e83ff19ec313417382e62dfa0edc79f16f5060e41d86e082cb11bc10c816482fb2dfc25f8c55059d01de1de821f017601da08ec951023902ae5ba863d0a25027612186c4812307fc0484087926a1932039c00f02f901b6093880480c7007400c81ec80b7228c24340258842105c20f8b7303f601b45bc8353069a01cc5bf85e70aba10cc0128b7b00da2de41a9841f082e0d3403985e70c1e2dfc2ae805b081e22cc05588b303f6107c039806d16f20d4c20b834d0bce016c5bf840f0842018c02d84ef1166107c039806d16f20d4c20b834d0bce183c4488b7116f62dcc20387c716de010404340638306183c448809509ee16d45be8b7316e2157403180d90b96120c04e41838ba22df2055ca9b0e7a1cec5be80f50ba206ec04a88991206026a012c8570362009404a824709ed02765b981850da1026e39e82230e7603d43e9407380e6158c5be408796de2dc40c185e1034901ce03980ab00b622cc2108417083e2dcc0fd806d16f20d4c1a68b7d013a20fc5b88a1b02ce103c1db82c900821bcc3088481030606f404d8087111e13bc0d98a9b0d5e079c0f1873d06d6220444487970da6172c18f84f10a8222645bd40ab96de194c5bd409d82ce215c0d882df0e06025427b823104e101ce0368b79069a07ec5b9841f082e108404b809d0842103c0fd841700e5027642b81b10e0613dc5be856304622362039c0730ac62df2039ca1b16fa2dcc174809704b20b5c46c878d07be03642d78b7a80db07ec02d8b73081e107c20b84211166081c12c81c50706025c17480ab047a01b42b18b7c80db20fc443875714362dc443c821316fa059c16b88d903b61e34039809d0d3a03640368b31109508f642b819f110d02ae1038b730842103c174809702120e0c0fd805b083e105c4598b7f0aba146c21980ab00da215c38181cb09ee08f4138406d8c1e2abc5b982e90cd613d454d8b7116fa084c39d873d10f211742e8846f11b206ec27b806d04460a143d9860a840f07ec02d8b73083e105c21088b316fa081c19f88b3033e221a19fc56316fe146c3078aaf15361cfc1e34207883e07ec5b9842110ae1a24459841700b627e45be820707d22dea103cb7310ae158c28d860f155e2a6c39d873d16f603d447d407984262df42b1833e80b72dcc20f842106c60d94103835116f20d941b1840f083e105c210805b06ca0d8c20a836080b72dfc2f3855d0c4a134425b83fb0866025427b807900fe0edc126824706f2016a03cc09509ee01fc5bf855d0866109c5b983b7048e2dec2d68379082224bc03c4207840e196212cc2e904b10d864598421082e103c5b9835116f20fd45bd8161037a24ec4e583d1012e0ba412c8b0906c216dc3b3855d05ba1bc45be45b7923209c21b0c867127616dc1b043f586a22de420b84210b76025427b807f07e909f63b3855d10f90096055802504f9096604b82588b43286c44441ab83562dc2133c5a116fd02960ee8901014901a6041806904cd07665b982e303b1136660984d88c3b2284111861c9173040c7cc8f4111712416041806904e124060ee802903a923d634489f901ad075e5e981d6918b2ac45578b7100822de2367c11f0d9d20fe50d8890903b1c3c585818c8f432c24462466b8e6a19aa3c9c451088a26ea359c83f092104763c986b2821f047421f810e87530d040ee80290d390c3e2d8803c81d30c3c40e403d96de00f408c80e884d7026418a879d0f4209aa0e4cf4d039109d65ba809704d5056e13a815a87431e3c0d2805101e50b1e13a82c6813b2dcc0d485cb013a076a163c277058e0e841d481a891df2dcc2e581a902ba076a46cc16705d209c232dc70f0cb5233e2ca873b0e7a0daa466c93b09a91eee5be81e303ce172c18f87ba8a4319ec06886df16dd0fa6449859886af0d5c5bf403396f2219c5bc8aaf00650cce5bc8893066502065bf85590ba21482038c18516e5018e038806307d10196040806507d121be3fe886e80ab1c0c02a487196e60614438485588ae2dcc6df8dc710a91c8e70086fd1c3a17721e5c89d0e450cc65b78637139e0cc2172c2e50795232e194884e8217023429d80810215)))) (q (q (q (ReplayFast.packedGroup 6 0x1ec404b8765101e23641d4867b047e0bba0eece0d03ba1772083cb750d960bd42b68e3b0e22381c08381f3055d041e083823b01fa2152101ce050ac20bd42b68e3b0e4609d4388820316fe0b842fe8d3701fa2152101c58b05c21c4410482030e6a34dc336883b10061e243c584030a861f745b9800105760d5c11480750e05080e07e820316e60c346d44357806e066c066c35301990b8669182d910a909d613a80fd10a909d671d8d3708ce2dea120c0fd08ad08ee69b846716f5041e390810716e507ce42a80fd1a6e1e0416c8d2316e619b45ba80b5102e07ec15d886313f202cc37586a316ea1c3c585869d062a09d20eec73510aa058607e82d91a6e060c6914139812e07ec46c8b7c816724ec5bd40a796fe1dd440b82bb10761a244fc889f0c4a17c4397873308be0dac32481f3016619645be80590b49022e703865080f300bc17a8e3b0e6a07ec2b68df905c217645bf8b731136229c69b866f054a022c17a8e3b16fe149c05388a7016a0e0c1e780790b25029e5bf851f0a4e145c15282e103f6025c0b0813881172ac4448823b16fa1414307804d02ce156c0ee848706ae036c0538241011606a2337c0fd16fe02d4356884d1b52080c703828d1c061b8c6918621114e2dfc30688908bb70d0c3ce408b8116236211dc8a70e6a2ac45be85050d9105860b085db047609c2083cb7f016a07ec15d858b10e61bc40cd88a711222df430781068ca3380c14645d994361212157c8a7107d00be15d8df90d7e1a5c0fd866f016a0acc0178b73055e162c45385351b52080c16c87e11a46273c5bd402f96fe2dcc0788da9040603f416c8d371a4600bc2ec45438bee150a2eccdf90ef62c2c558871d0e1e286c34f85d90f3a2074328472189da2dca337c89b1a6e03f442a428b8e4221543ba881701fa0b643378d371a4620ec14589f90e5e1ccc1b580b308bd1c862768b728e232dd470783d30c791bc60cb86148dc32dd470684b50c791b7607e8d3710760b6469187750f721cec2bcc73d0af11b2e7078b7500160f4c2b346bf8016381c2b045dd9c0e386c2ee46a99a6e1ab40fc46a1858237e40058e050ac11a5e7068b750016159c2b084b51bf23812334c56316f918e606287af06f5095e05482568523015c1484571876a15c2223c83116e507c65b981f10c71075e5b9850302ce111c174805703ad18e65b982e90cd110e658e84388c5f18e4433862e87d31a241f4465380860104270462791ae2dfa301c7751022189a2ebc41511f9173e5bf8255067516960fb834087470e8c5b7458d8d1e2dca279c4f3124d154e0bb818e80cb0234032811089fb034433d82a8899b24bc4734063924e133443d85a4800b154c03187730009111e5b980570a061b221c2c0150026162c1c2407b96de01ec097438d85c60e3220cc3510b0e137200fc1890046007c00d84fb11dd08d65b7867b04690fd63848602878b2dc40938121157e175c1fa427b8fae09ec5ba438b842613ec2c9438996fe24cc27e4233878a24cc11941d583ae075208ec465153503c60c2835a8123045c078402f805e080c16c8d21071602dc34b86a90e362dcc6df822f1b8e207c1c4859f033a07dc0cd81971ba60abc3a98419012206942278001146a27e4453844712a2270a017c20305b2348434b86a90d422dd408e802f04aa22c411786bf0d96173c4e1402f805e1c6c6df8dc70b3e374c453822f0ea61d0c54d402f871608bc017858c8b9f24ec5bd438b84060b6469086a9114e0e2a017c20305b2348440f80b5005e2dca21dc723038d05ee0bd843a88ff2dbc33d86528547009430b40ab96ea02ac41e847e853f27e4388429b8e7a1e9200bcb7d016a2dbc14f82a70536004406788cd16f5004600b801116fe11b4188429b85460a6c5b985cf0b2d1b4e2a0849a81db1144183849901d90836237820c8af30e9c4e7886e8adf15bc2bc887b1dcd11ae16c846a826b206431b8b1d0269038e07180f28d9f0c5c1d4831f07b1045608b808d02291b265b981670e911b1607a80bc81f302b407c83ec8d8303d4421466f81fa0b6469b866f1a451afe45885428d3b158c5be467192021a740ee42219536088232dc31f16f919665b786cf01d5194e4688b6e8c9b2dec49783cc8a7f2df4281853e82af2de444e8b7116f22adc0ab447d939e11f231ece1b1c6105d621788c282d302d45b780cf119a2dea0abcb6f16f227542ef817502ae05a2315cb7d053e032c06385d116e618ec3c18b7a8c4f20d440744df8ee6137a312c625016a2dba312c0d1019e222c4e78b7a8c3b273c304c6370d6917c65bd85b1127626f2253cdbf16e62dc46d584a68bcf035c4e788b101ea26f21d7c3af16fd0ee61da83b908e22dea189c31316fd078602781e703c112ae5ba816712021c0442280670955178640f87350d91173e02b8b7302c6140c0ea4107820e2dfa2ddc1610c1116de0f5876d16e116d6011801f16e205442e5890c8b5f13bc55885f08b5b016410981d48ad726ec62989b88acb1c3c3b4417d82fa2dfa253c68f048912862ea87f688cf229c47a41f5916207d21d4c7ad0942129c39042ed85da2dd21afc89d110d06661af8b7c811f2dcc5be816709f6119c04781990751154605b80d1136d15365be8b73064a01e2115c5890455152607a8922875f15641d7451396e20ae40d5450f96f2) (ReplayFast.packedGroup 6 0x1845be4145939e19ec4dd85bc824704ec3ad83488217273c33d881906ba08d200fc1890486016400f883b16ea0d045be40e3828a050c27f401f914e007c5be4047848602343b084af02460cc200fcb7b139e19ec3c98b7909ce062440c8637008e090c02c81df003e01841a8837f0f8e042a030c9cf0cf61e4c3d380d7137215ac5bf8b79048601640ef85590216078c2e588f701b20c7c07c809300c20b2c07187ee808f0104023847e81c7187c18d40dd81ba038a1a4c45b052d03064ea867b048601641a486b50d76047c05a80f2805b030401643c996fa15642e8849a875b2dcc44a85930316077c5be43ab8c1e12e4277844e86f719dc40f85d30d690de649d8afc86bb047c30e42ef85561b3417742e18ee20f2215ec3d310bd068e170843282db37e421d410196de045c42440ff89663cb479a409996fa06942e884f9011307341b7406f88a227c404b80d8806f0ed45bd84671a6e1884691823b16de1aa421488a71f962de43e68bff00de084c32d8dbf16fa022424984850c1e287406d83d910261d8c0b1810316ea035c14a830b08a216c40dc803707ca10bc3738099057603fa044cfab16fa008400e81ad1a4608ec1458b6f0d5a3b1c5bc802f1e2e0ed47ab8bff07760ef4796802311920f845b88dab0d321a3c12f83ad051a02240808b6f16e2149c299830c8203036c409816316ea383418584c100560b6476d825110da0efc15585851e7222e47fb852f0a720c32037c62100de109407d80ad0e6a2dc404440ff8a8a0392044cb6f17fe0f642938533061901be5bd87ef084a2dcc39d873d0e6a229c037862116de0fac27a8aa30e6a0ed45b88b7317fe2df418f80890b620a544004089918a13bc1bd810107b2149c299830c80df109439d873516f61cf43628b73114e2df42ac831f01fe2df418f855916f61fbc2128b730e6a2dc40c5873b114e008c00e85b108160c1c1f6854101b20fe427883d90132024c04b83f302d6183c2e881e516ea18cc551805116f22ab404485c300de1bfc26a84130d161d8c3fd87f913ee21743a7840f07560f340b681a30cbe0af41bc84630c7d03fe07f81e50a160f6207fcb7d0fde109439a8b7116e6229c5bc850b07b2183c55184ef06ba2de4020837b01fe14b21aecb6f09aa0d742e185d087d72dc4453860f143a10bc3b18b7d0ab20c7c1ec80fb02061b1406d881302c62dd4373850b076a0eec3ed86210616035c14a8b79006e11442d8878f07d602642a286de8a17040c29644078e762a6a037c8b30b62101c4dc404f83ce013c03742db9d9e0b6a27fc8190c110fae1f28bff07d51156171845489ef1b3c5be41478b16092a007c00f0bca051a178ced105e113b649f893b0a35125e5be84f1180a125a271c5f516fd106627384188957156446543e187c21f4224acb730f1a082c31d8b7c88f70aac177887b1dc511e646d8ef088ef01540d2445f92761f341d7402996e6067436880291049110608c8440855323a447184fe84a72dd404b863b17c21bb211ec23d0ef236fc235424b819e0b8c15440e78496094c07344578e060aec30a44339e2e2dec7d5849483ab07545b94427884e2c2c219443b9042217c160843987a60daa214c59f0d7a03f21fbc5a70d7a0982166c18505990fc62e587950b960fc41fb880c88072dec58e850a87bb13dc5bc43cb89c62dc21c6c0f509a90e1643389cb09fd0e0e4f88949136d0dae70685a6869724ec40542f7829a059207ec0fd0ef236fc16142f584be246c2c68da8814f157c05341f9848207e2177ceff11090b9677f889685c33bf444b42d185a215ba16ec2d11dd1035606a856e85b7035477442d99c5e0b6a160ce2f12110abe1608e0480170b0400540b981723812145c0b91c0d09e605c800a84eb1b8c23c42618dc611ea12fc6e31c0508f616c847684770b6422b40fd81fa11da118c1850719087e2558b72811f0254047420388722dea0fec21f070907ce3d08b7e83bb19ec1e541c596321daa02ac34b00a90496092823c82c316845bf415b90b22dfa00fc01f16e504e60fe85ba824f049c118411b9a6e1ab41d6408b8b0e0f7203cc22f1b7e0b0403c808b02c219d2083cdbf058208bc70386bf16ea383437081610a960bea059c4450701029e2b0843b04bd01e670386fc805f00bc6d5871b0172046c0178dab0e3602e403c856d027200bc03c82f50ada029c71d81071b561c6c05c8b7116e608bc70386e1016607ec2fc4107805e01e417a856d014e041c5bf41399bf23814117872282371b2c2b686fd1b561c6c05c822f1c0d041e5b8879116e5029e71d80a716e236ac38d80b9045e022c2f786dd16f502ce6d5871b01722dc4117808b0bde03f40b088cf1a6d029e3ba858b16fe2c2c50d87d5059d01e60178dab0e3602e411786be805f00bc6df82c0805f002c1018df9020e37e401782f50ada38ec0ee8df9005e0bd471d807916e60b7c276870d014e02d40f98451012e0714087869d0236025c0fd82df16fe02cc0ce84d70aee056c18b813904f209841728b7b0c36183c06d41f39bf200bc17a8e3b00f215b45b9870d16fe02cc145808b102e07cc16f84ed0e1a2dfc05386ad1a6e1dd4400872f0e66117c1b58dbf05ee348c21487b716160b720f9c19d09ae15dc2c180b505761c340fd877503e62c2c5bf41f386060b745be860f0ece)) (q (ReplayFast.packedGroup 6 0x158c0b382648113229c37f403782c201ac04b82e916de1e045878a1b06f22dc45be856302ce00dc1dc80b3088a02dc2b8872500a216fc37b81e30bca236405480a1013205940dd87590452022201bc09b16f200da044c0e101be06ac0da83ab011101ae2ec806a804f013401380f2823f1e0458783790f461782035ca1b16f601ac4668b710f02173419d406b96f62dd40358a1b028a047c233414596f20514395873b0e7a1bec284835911aa272c08942298e761f3a035cb7b00d62de444a8145155e1cec39e86fb0cce2de44338b0f1396063a04dc8290d161a3412a834b06be1cac475809a80d701ac08f41eb9da23b8c279411f96de17645b8811f16f6286c430411f857e06141ab86f9069a08a2035cb7516f600de01b81850bb22dc201bcb7d16de02d41718441114e24ec37f8781161e19fc5b780b50bb2286c319813b111a01245b88b2b07260afc020865f006e20445b882bf09de1d5425b815303d61e7408f82b6806f113c3578aa3100220a442380d700d6114447588ef013600dc32380d8823f047c21841a39db6094443683bf1d9e0cdc0d1401f803e1ee2135c02300420f8211ac01900360f82116cabf06ed06365bd831d0319089e15587e3013905f65bf878102f9016602c8b7b03e72dfc3c08a1b03e507161c28b78830f21040f64149845a089c143414393a6071209fc1990d3100ae0c3802a8277206c55683d480b3082402c8149028604ec1588b7082772dbc186405996f62c7409f805905ca2dc440b870f0e6a1c745be813b046a1a2444d8b750ab609ac2178485104909ae40b877f0c5a14dc13585fe85cb2dbc18642e181ce0c8420842b195620ac214cc0b50b8908d609d845b053105ee27d846502f5058e11a8e16827f04fc5be41419396193209fc16316f60b84557889d0ab204fc30284e9021610bc478809a827f22740a0813f0db62a6c30784ec85c32dec0b189cb114e2abc22f884311da237447b83ef027610ac2f1868b104e122a15bc811106a1f1400342b58d160e0a158c8170e6a1592056c0fb015a0f6214bc3c5085e18b40c689850bd9086e50d864a831b18b449a84c483131d8c10c416382c6286c5bd8559076a109c5578823127622540c4816314362dec433841f16e215641da8427155e24ec44a86af08ca05ec4e585528313221c551814111e204c433289cb0be505ee0c4841882c72dec0b18aaf02e6183c44a83b5075e2a8c2ac842711461c2447b88e113960fbc09d827c82c72dec55781730c1e22541da83af15461564213886711461c24478851081a7085433d8b7d0ab6086c0bd83b5084e06345be855b02f60ed4213821b02c61dd440c8a1b101e01740cf8b7116f60de417b87b70886088c00080d2831b0c4c00880730c1e034c3ba881916e20634387844a843705ec5bd8b7d16ea059c0b187c7043617dc14b418d96e21cd4558870f031a21a214bc17101ea1ae20bdc29702c61dd43dc8141114e05ec5bd429796fa2dd42ad8167042a12f2042c5c3064101ce042807284fb03d4472426385be0afc00b8215056909660318f208493371c214423584be1af448d417b8cf61e940b8c77d0e761ee20b1c01f04161dd431d8b7c828b22544434123924e0b92085caaf085e2a6a084cb0b04b100262aa8449001103065b88ab10e1e12142498a1d0181038e3b782ee813b3b3c04e40c992362082060cb710c261b9204ec2dd08f501862cd82e0803f229c00f404795922aac54e401f96f6007c5b8867b048618dc4e78735008e1aec41d86c70d860dec5ba806101ae270c131827d127603d42e7858b0bd21c9c3078364808f19ec4e78637048601643c9809d003e2dc433d8807008e2dc439a88190fce2244217860d0b1604a204ecb7f02d203cc084810b06ea04ec2e740478cf6201c4e780e30c6e20642c48b1d0e1e2ac4306870d0f3a05ec0b88330803f007c44e801f16f6273c31b867b00b2030402387cd00c2201c4dc84510836027413185ce808f2dec00f867b139e011c35d883b0d8e132c5ba8599028a2dfa023c185003e2dec4e7867b0486206402c8793024619ec5bd89cf0c6e007c06087930486206402c80c910ce2abc06e88e50fd6011c4ba88f709ea0eb45be860f0ab21eea091cb7f10fa21842cc8b7d0ece25f430780470f76077a064cb7b0cf618dc00f80c10192219c55783c701ba237447240dd963a24f407a842f0561030640c85d5018103265bd89cf0cf61e4c0c2801f0486016427380dd0b8603242c3835107f612ec5be40dd8cf618dc40c8129018204ec3d28b1d085e22da00fc8a7003e2dec33d8807111901863e689c2803f2de45bd89cf0cf6007c03086bb0d8e132c453842d139e19ec4dd4061914e20645bd863700b2090c00f80dd08fe04ec33d89cf01c60adc2fd8249052e1d2c0918b7902c62dec33d8b7909ce08d45bd8060846b2dfc43087a716fa183c27d848082c706145be8a9b153a183c2d688f702c626ec4e184090b8624ec14240618b122df42e68209119a0eba00fcb7b0cf6273c00f86bb10761b1c36184ff09962dd4131813b0b9e229c0a2401f96f6229c446801f16f219ec5bd89cf01c6090c02c8793046a01841a9834d019210840d280f3037a042c09d8123056e03d42fd89c3049223dc14b874b153901860c28b7b00c22df211ac2350b92162a11acb7b030a) (ReplayFast.packedGroup 6 0xb8c02b401f802e2df427d8b71005206745bf8559003e139c26e834f06aa189c11c8621061a2dba00fcb7f00522df42ac8b71003e2dbc1868208803f2de400f80308053005c14e82a101ba19a45be8629011e13ec0b3831f04e200a41ef40dd802e16245ba878316f502565bc8ab7012902c621e812b000502a60d4831f0da502565bc89cb066501ae3568d37115a0fda02fc915122600ec454405d90b6094a02bcb6f16f618dc5858819016205644ef820305aa1bec0a585b907ea1c240ca85ed04a500de0d386130f51007e3e680b0802f015c01b8b7f003e02a45be85590652140c00b80950e6a226c22a844d114e046455888c30b2608843078a1d143e057424487630a820ed447c87ca80af00dc5bf801f01522dbc33d8095006e007c5588b7f16fa156419485030a7e005c39a88171136017422a824300ae1134453892d021a201c110806b07da05740ab805f068a0e3a054c53f16fa2dd426982df042a11b435382ed034902663498773030d02565bd8099003e00dc5bf809505be08545be84d305da1a9c2e84095820e1a2404c8b71003e00dc5bf869b01c2098c2de80950a4e0eec1de87cd08562de409c8476812b041c04c8b71006e2dfc00f80e10b7a02a434482bf05be005c34d83a70aba2df4269853f0a060ca40b3846d03c2125c06e8b79008211dc0828531012a06a408183e6820f007c04c8291002d03be50e825a81332dec04c80ef08cd04165be815d10fe125a06ec03716fe2df42ac801f0652140c44e8aaf10ce10ac06b893901ba1144111850d0442183c0ae8541091103be01b8b7f003e2dd404c80ef074e0d1c5bc889d13962abc43382a909d103be5ba809916f6038641d877516de1ee439e817110321a2458e89cf0c6e04d407a8631029605fc0db40a99076060c0b8857881332dc400f8057089a005c1718661021a024c035c03716fe2df42ac801f0652140c29f8185089a02a45be803716fe007c19485030a7e113402b806b065211340c88323068a0dcc1c7406b96f62abc4e5806b10ce0262054cb7903220c8c1a283c9061603e404f830881330844428407f955e0712035cb79155e219c04c89cb05521092022c3b508ce2dea00fc03716fe02a42c5801f08ce2dea00fc03716fe02a42c5801f16fa059c10a855d106e011403f8b7a808b007c01b8b7d0152229c15282a705be01140138b7f0cf61884082404596e2007c01b8b7f042a2df42ae809711b202a4153858b05be2dbc220810f00d6007c5be803716fe02a42bf8575042a157404b88d916e20a9c16f8b6f0882043c1ef82c7106609cc02281e909d6073a035cb7901c203bc01b8b7f0152007c5be88a70aea15fc0b382df10e201ac1c5410596fe157410a809711b2162c5bd80d700de0f7a077c10504fe0a0c21a40e1914e1f6c400868b0d1a042a054c01f006e2dfc10a855d01522dbc0708b7101522dbc01b8b7f003e08542ae86210a3618ac42640e196fe188428d860f090902a600f803701522dfc10a829916e22df45bf82150022059c16f855d114e226c176870301c102a600f8b7d006e2dfc10a829916e21cd405a81670aba025c45388d901522dfc10a8b7d0aba059c41b829916e20a8c03f8b7a81532de455b85c70a0a183c40980db090e1c9c1e780a9062e1efa070c73516fa12141c5860f01b6087a06fc0d70d1a1b0200fc03701be007c5588b7f0b160ed439a860d089d037e00f8b75006e2dec03fc2e30e6a229c023881716fe2df42ac87750e1e2ac4212813b090a124c1c58b1d15a2183c50e876301ae02cc30189eb07ae197c3ce820900fe18dc31a8b6f016a194c15d80ef068610dc2d8829512aa13b4521857f054a29ec0bc845d09ed007e00f8b71006e17345bf40798ab2111417181fd011a0454028870a80d72de4557889516f61cf439d80f50c0a071411488d5099101865b780b7008210b45bf82d700f6039c2e88522803f01ac03c8b75096a38341178b710d1e36ac6df8061030634dc161891b1c2e19cc4538b7d07161dd40c287b9048611740ec867b003e00dc5bf86211032041c2128ac915a23e647ab85591f563b6c7fb8fcb16f63c5c58e813b0c6e22f44e7813501ae0d8c07a879313d6236c0938717024a197c77881131d8e23fc3ce82b90af621b40d18153077e14740d9851305ce0eac3cd80650f7501860358079045e041c6df88a716fa0e2c5b8868f1b5600dc5ba84b51c1a3fdc7e58d2308d6246c70b867300c102ce0e288db01ad01861178b710d1e36ac6df8d2308d6246c70b8b6f1f323d5c7d58b7d1db63cb45bd8f1708ce34dc35684c1073e0b4404d83bf1e7212b42c8849d091e2dc45b78fab030a076405a85b5105a06b44648060814301340ef409b9db61dbc113409996f22abc39e873b114e03d42a486c1038a2874469860080d736ac38d822f05161b8439e873b1f32229c7068b75096a00dc7fb8fcb16f63c5c58e80f500d636ac38d82790ace08bc5b8868f1b7e119c69b82c312361cf439d80f509aa348c5b7811b0ce60bec35684c1073e062c7ab8b7d100202d417185b5105a10ac01381ad07c23b1c0d1406b96f22abc2a489cb10ce28742a940378bb22dec5b8803712762dec46681610b9900de5bd893b16f601ac01b846716e22dbc0b085bc806f2dec49d8b7b16e2026401b8184813301ac04b82e916fa))) (q (q (ReplayFast.packedGroup 6 0x6745bd8b0f0e1e2ac449d80e316fe286c19e8925015d00a600780290a6a2dc2034c53f0621001e41c8006805300a405a88a700d100a60148b7480d3003c16f80691562286c32a853c80532dec01483a7114e01a4587870f1562286c085858901c615a2085c00f016a08243774069801e01a416f810b077a0eec05a87030a79042e453802913f208245be8b7b0ab20434307851b0b16035c341810a821b229c01489f9001e082403486e905be2dec3878b1d1562230c32a87390f56162c07180dc80d301a401483b516f624fc4fc80e7114e1c3c58e8ab1021a162407180dc821b003c05a82090ddd01a65ba8b7b00520e9c1048b7d0ab201a4307851b0b16042e50f8a1d0d560dc2034cb7516f600a41d3820916fa15643878b1d156201a42c480e3058a113a034c00f002201a41fe86ee821302d41ad4107850206da082cfcb0609037606b868301b9039e34385b281c728742ab40e19f321a1206ec2c502e90356341838281a7183c46140c187ba042a014c00f05c602d401482bb066900a60608075033615d42bf8b7d0ab2174401440c1801e0b8c05a833881571bcc37c402996fa0b8c05a8703064a198c0558028815f1ff42b440ab83960734248401781fa1af400b40a99db615ec3f180d481373cec7a8408f9e721642005c00b0ac1021e2af856080f73fdc23a40799fee0ab2039c0a916f901a60398b7e801315f4004406180ae09d202ac00d00a9016e071809a80af08f412f40378e2a00da00fc2e30e06128a00bc1f90b3d003e0078b7b0f8e005a007c01716f6007c5bc8415001e1cec0c4400f802e2dec00f8b79001e225455784151536287c0c4401f802e05f402b801f00b601845be855b02ce02dc100812f047e09a2030c05700b6007c2e1801702fa2df42ad8b7b0436018202dc00f16f6005c5ba806900b62de2034c01f00ae170c020842d016e2dec00b8b7504362df40be80690ae630042be820d059204bc415807b00c20e8c0d280530986093c11f85d10de6153c1d480e9101a06040d44069803e015c2e18041085a02dc5bd801716ea086c5be817d041a0b5c170405b882a06240d08a1f00b5017e1df858e80b7229c557840700d2113a02cc89d0215015e0078b7100ae183c2424057802e015c0be801f0b162dc400785d9003e2df400b817d016e156c01883c30782115a02bc00f002e2dd45bd8057010e030202bc01702fa007c2c58b71102e003c39a8b75090a2dec58e8ab10e1e053c00b8057052e2de202bcb71102e007c05b8ab10e1e1cd40a78815002e05f42168b1d0086039c0a4823300ae17b443289850805015e02183430575003e00f800f002e161c0be400f802e05f4007846516f9003e02d8b7b003e003c58e8057002e2df427d8813090e0cac02c862f112a27c40eb8387120e2a3402f86d880b3034c02c405b803e003c5bc807916f9003e007817d002d003e5b8808f157e2dec433870f163a003c3078a44801f2dc43878817011e2afc5bd8867163a015c00f801716fa13ec02d8735029e138402180ab126e0f0c1e081db067e1ac43af800e81572dc455f88170e1e053c1e2801704021c3c58e8b7d09f6016c55f8867065e08b42dc86230319023e0478b7b002e2dfc49987810b81023e5bc808b003d01e600b817b02f9015e00f801700ae161c0be4057802e2dd45bd805716fe2cc41c44057803e2dec5be80790c5e05ec5bc8895155e2de458e8b750eea005c49789cb0342050c10c8141038a063c346891108a602ac389805680f32dd45bd808f16e21c3c40b83c5002e06843e48078811f007c0458b7880f32df423283b1003d01a639e8056803f007c00b841d16f5015e3d9860b034d007e00b801f0e76175c5bd401f914e2df40348b75002e007c0be855b02ce164c1098b7905d201e402081d5009a0ad4057868d085e113c2778b7b125e239c2d88639002e01a45ba82e902fa156c0b38057011e06a2057c017051e2dea047c20102bd01e65ba82e9002e05f42ad81670b26084c5b88ab111220f2c30781f1090e036c10a82691156220a034c0690e76005c2eb8b7a80d3229c5bd801f0b2604ec00b892f163a01a45bc80410eea27c414786ff082a239c2a8848311fa16c438482bf0fe6176a034c01f16f62dc400b84930bad007e00b817d003d015e5ba8069015d007e2c48017003e2dd45be846516f212a45bd87750212105447e81bd050900a61d480f2803f2df427d84650ab6059c06d8487033a007c10082e916fa156c0b38905015d007e3a6809f0351005e00b801f16fa11945bf87810c1e0cec5bd401f803e07cc5bd401f803e1c3400b401f803e2dbc01488cd16f500a65b7802916fe2df42ac86210061007e014801700ae1e0403c8a1b06a2007c5bd86170675007e00f805716161e04387881716de023c5bd8b750c6e0b7c0fd831504de2df2047cb6f003e015c3c0870f16f60a4c50d811e80f3007c02b850f16f5015e00b83d116f9007e00f8169002e06745be84fb0052015c5b884e709ba0d541a7823080af015c00f8b7907d22dea02bc05700f22dc4014830d003e1f5429c816080f3005c5b880570052007c5bc8079003e1e044468b7a80f30b8c5be80b5061a110445384fb0326067406e821d16fa156405a82bf05c6111403c808e81bb1b5c5bd408f88ba02a202bc01716e22df400f8b790326) (ReplayFast.packedGroup 6 0x9e003802716f2022c008400780222b9c046840113f226dc10480d1000e16243778b72800f2dec5718011001e023414f8ae7080227e44db80d101462dcc10486ef0a322024564852515ba2cac59189cd064e230c2b48ab10c32217409880e302ee235447887470e8208943a281070a0e04ac00340a395ce0234008840116e214d45b9408d8022007c3868b72803f004457180a3003e2dcc10482bb016a12141ad401f96622dcc00f8011004e2de45738b7d0ece2dc410480b50b6a00dc186852b011a06a418f86450a59023603e808d022e03b2051cb7301462b8c0fb88c281472dc40c2401f814614bc1de83bb0022007c5b940a3802202d2013cae315ce2cc43b3802704262df435b84fb16e5009e00880f116e208245b9818502920c345b98185002202d45be858b0a560a74297859508ba009c051872900e5052605a82bb04120d6a078c0b50576082455b8b730caa1c342e3835a814711441a58b7a80f7028c12b407980be0e9424e83010b3621d403d80f100f207420a3c9d1085a0a52007c00f16e5041e3528106800706b41878002826f0ef420640cb9eae15ec02d80cb0cba04da0a2cf5700be0e9409b414182823b1a09bc49d026d05064f88893139604e649789c081ff02d422a409b874a03fc04d41198d560dc2087c6e7021e069a005c2af001503860c281188193032415e836b058102961358235051100a678b80a51e6a026c01480a186020282014cf170051028617980e080af08ec00b828b01421af402b41378b360c0443a807b01e201e40e8413385e20962014c133026e00a2052cedb014904ce78b8b7b0e3204cc014cedb005104be00b81628233067c4618b70820b2abc08c889d026a04ba070c2fd0b3a01ec0e8807901c20412094cb7304820922082cfc5020903c67e1810481a73b4416e407b9f9601ea047c581011d032e1df808e818f16042c7405780ae0a32050c91b0519018e0318f2280e3028403840a988ca034a004c5010011028600b82f480c3005c6df847305ea01845b94065838e029c054406190421af4030403781422dca001cfbd000628ec0b7401196e6004401b8b7b028a2df45b78093114e273c558820900ca08241da81470c1a1952032c12900ca273c0ce845f0271019603282c503ee24e409c4093914e2ac42c58589025201941628939143a12642f188eb15450196453812902ea174c453812915622a742278175143e19e40fa88f70bcd00de5b78b7b006e23342228145076a05243c680110bfa2df42ac8735103e17640a784650cf6203c5b98169033a090c27d8065004e020604f8072806f004439a8b6f16f605145be8081114e19ec45e80d7100e082409489390126164c24988f7006d024e2c483ae81032df41e88735028a08242c588a701a605ca008cb7b029600445b789cf16e600cc0a288a716e20ae41048b7d0ab22dbc078820d0b6a050406580c70b2e1e4c40385d10cc60c94050854080a3093412381b28023055c0a58b7d028a15645b88b7b00662dbc4e788a70cf61e4c40380110b1616242ba857f054a0a7415388bd08ce04a401389390fd22dcc10985b5011a23bc1f8807301b2077c28a809300a20202008c14516de229c33d88070412055c5be855916e200c4008846f06c22dca0abcb7b16de23345b881450b9a2dca0a5cb7116f605145b7814b16f61f1c5b7414b829608240788b72829f24ec50d8b090eb904e612581390529052e06780d1114e11f20a4cb7d00ba2dca01bc5a3006d02be55880ae802f005c5b9414596fa2dec5b9878300b9027e5b98b7d02ba027c1b7414396e62df42b18167023619c2013c02716e50506068867b07b500ce5bd8033041207ec3c18b7480e305b43478098806700cc0388b7f02821e344468b7a82832dcc31d8b7c8277025c2b188d880672dbc09d8b7116f227542ef803316f504ee5bc807116fe2dcc09d80f10c862dea09dc07116e60b345ba878316f504e617184fc824b1a3c5b8411f943e101a050c185014101c608f8b6f16f62dcc09280710b1504965bc8867155e0e744ef8113112a04a40928139045603c435b80d1016504e644a812903ba0e3446d873b091504d639e88a1153501c6038811f16e61732097c40701e904ae13d868080e32de45b7807116fa19ec557889d100e183409583af080e2a6c14d8b7a825719ec4148b7a824b2de44ef8a1d143e069c43584a080e3047c15c80710cad047e5bc8b7116de177c5bd89df0065013e37a804e8223006408840059bf236a4706826116ea2dc400281d282232dd40108607179e0eca074c0e90349023604687b50221046e2b181fb05be059c13b8928813337e46d4823d1c022dc403082eb10be1bd46fc843b10be013e1be8098807f0e5c01f804e81e30ae407841198cf610aa08ac92f0fb1043e07a8546821b19cc21c82d8814b07ac79040298e3207241ff82ff0b51003e5bd802916fe24ec0148b7f1436003c15f818509c602d410b40a183ce0b8c050400f814a183c0148b7b097e003c5bd802916fe2dc449d847116ea0b7c58580a50c1e0b3c558870f01c61954307820b0f0e1eac2678568814b00a45bf80a512762dea057c2c5089d02965be802916fe2c2c5b88a1b156202bc0ad84e306061d9c10587870f0a2dd416f816704da22ac3fe86af01b60292085ca1b118502be5b8802916fe)) (q (ReplayFast.packedGroup 6 0x1ea063c763021d030e0ce80e08177183403340b7825e2dca027c0eb009d02a66df80eb0d4101de6df80eb1bf20aba007c00f002101960328b7e800f001c03b4061800e018203cc00700f1029600380ca8053001c01440a1892a2dfa04dc6fb16fd0266003832c8063001c0184095800e148a041c93b16fd019e50d8b7e800f020c5bd893b0136019c50d8b09000e0de404c820b012a2dca04dcb7300ba2df204cc00707220de204ac01101c201a2048c0bb026d022e007801081072dcc3868010810302dc18b839480ef0f445be40718c1e0472033cb09000e0292032c19d033e06140858b7080ab2ac40484049802201f412e808300ce14ea00bc345002d00160028b728043286c7d58144800b2df4032868f16e200140108ab11436113a010cb7b004200443478b71057602d404040218412001403280110d1e2dc44538071021500165bd8b7f04120194008868f16e22ac40248b7f041200840f6806500221a3c5b888a700e201d41c580a9000a14fc244805501f60c8a024cb79113a07140388075153a238c002402181160194008868f16e2374c6e885b7038201dc3478b7100ca008450d8ab102362dd400380491ba61a3c5b8802109be286c55887410fea2dea024c10b0722025438384d100922c245bd409594362ac426f87f516f501de5bf807716f6025445380050132015429f89f9034a035c000868701b9026608b80fe81172dec03280ab16fe286c3478b711562004406182bb089e02065bf87390e62038c37d847116e901c639a81f700d101ae05d801e80d30aec084406580ca2dec49d8b7f0e1a0042032c01100ca067403484d716e901a603280b50e1a2dfc0038a1b094a03b426d40658b12131c2678b7b033a1e0c5ba82df0285018e5bf849f059e082c3b38007022100360068015040901860348b7c808f011c0088209016a2dcc18682e30dde2dc425185d9090a066c0cb860f050a2df2023c0110e1a2dca00fc011002f00143868b72800b002c0088209057602ac4538b7b016a007c00285b100c224f449c8b73002e046450f865506b5005e00882090156229c05a82bb16e606c43e68017008e0d6c17183db004e1c0c32a844116e21e4c307813d16fa024c20b8559064a20ac331871f0a59018605588a716f600142d880170016007c00880b5060e1494030804716e50186008801f114e02d45b980278022082415d88c106b60b8c0cd819f032e195422085930616183c5be82130ab201ca00bc9f1027100160058b7b003e004405588a7016a082415d806b13e224bc00280d501ce2dcc217865506b5001600880ab16f601ac08a848d16f2002c00f80b50576009c01e806107c206a45b98edb01562dec2468ec7001638ec008800f1bf20454691823b017234dc35680170e46071c43680650966007c45380b504120aec7ab835b07b6067c381865516e202642c9810b0c1e2df47d586951b7e0c640918447018e001446f80630136028438c8f170b5501ae0058b7b003e004405588a7016a38ec0078209057637e476d8f2d00d6007c00880ab114e02d410482bb13f2035c3418687085e2a6c5b9819f06b501ae69b86ad048202e40308b731b7e06c41ad82e307b604a40cf844116e236a439180a702163eac46480930586071c78b8d23004e3e6403883e1035a032a030c011114e02d45b980478022082415d835b033e1c0c32a85930c1e2df41098559064a1aca017c0430082105a00fcab116e2004405a82bb07b62dca005cb7b0156229c067802f01562dcc23382e30022229c05a820905762df402e8559003e002c3e6893d1272313c3f482230426011c5be855916e60b8c0088441114e124c24280a90ec618343c982a511820202023cb710b6a0c340c2820d0afe15d4023846d07560e8425b811707e1011e5b8804116fa110410380a301e60e8433183250332150429681bf087e1c1417c808a801702ac4538467005e2dcc5be805d003e15647d582e3002202d42208f2d001e37e46df82af1a6e04a439186ad05763b6c04488bd1a4620ac4568061035a013c06f8735092612140548425008e0e2c50e8ad10ec63c5c14a89b7139a11e4258800b013e05740cc8702801736fc1578d3702521c8c00582fb00221ab40308b7d1f562dcc76d88c903520c7c7cc844701963834035839e81bf00440078df91b7e0abc094872300160bec69186ad16e616d425383e111923e6478b80ca819f2de44e58aaf0226047c06f88db084a13d439e8a1d0a91007e49d8b09003e02963c68048805f00440078df9015636fc15784671a6e04a43918b7305c61ab445380b504120aec76d84b3099a0a3c08a848d082a23f44e88d2316f23b1c50f8493080e009c5be8fab115a018401e802f16e236ac2da84a7118a024402781ad0a421a441f08f9905a20b6c34a8f17046e02944878701029e0512052c09d014a0aaa027cdf9009d0296052839e8157004407883b50b162dcc26c85cd16e202ac5bc889d0c1a19aa055cb730b16033c17184a3032e01d405540f18e1a2dca076cb7f000e099a075c00f0021013e02781250219038e0fd82b2800f001c3c18b7a8163070409680b0814713dc008404f9bf219cc027810c81232dc416484ef118a06aa046c0b70121009e03e811701d5001e45380270022001c5b984d90bb217345b8408b96e22e2440684eb035d) (q (ReplayFast.packedGroup 6 0x4fc04f400b801200440008b79155e2dec44e841700862df44e588670032002c09081b90e7a0b4c22c813509d201c45b88b73041a02cc19080bb16fa156405980310afa108c2b980a30da9002e5b98b7b001200045bc889d155e047c07a842b04fa11445be807f0032003c008800b0a0a1cd45b886c50432245401d81a90ab20ed407c400b96f600240008b79113a2abc08f80f5085609f42288b7d00fe006400780110432245446d81e5073615641da8b71007601ca004c00116f22274557811f16f601fc346868b0ec610bc27488d500d9000600c801100ea0024346868b085e12145b8801916e62df4106800b010a2dec5b980090d1234dc33d8d2300221ab46df88ad00ae007470680b7009e02a417d801901161a34345842f090a129c1688b711e2e004c004868d0d1610bc2428b7100322dcc5be820d002200040d28035002d004e41380591d8e027416d800f089e01540a883e1005e1d8c3ff815309ca05ac55684ef0fd22b445be88a70716002c49f8fab1f321a3c1648dab0c6603440258df91eae022400984b10e6e00f4234803f13a200a42668f2c80170024346868b085e12145b8801916e62df41068011001600040d28035002d002e004868b16fa002c00c808b0d1a10bc2428b711e2e2dcc3448d370cf6348c00886ad1b7e22b402b801d1c1a02dc02780a905f6129c1688f9905921ffc06888a7001e209c3b1838b00b2113c277805502a60544272816b00261cdc01e803b0b5e0db41b3869908da17aa009c3e11d8e3d5c7d58b7d035a06a4463831f0ab2016c24887af018a3b6c01c85d080170024346868b085e12145b88b730b86004400c82c9085a19ec029800f041a1bcc0d2800b000206a4413815100aa113a004c011003201d400c8b7d0ab200440168b7105922dcc453800902ba004c056838b006d00265bd800908ce00b45b8801916e62df410686f300220114012800f035200d4005c5d101d1002600c802d16e6004403a8b71004a229c5bd8b7d00121f1c4e786210f2601042e8802b001501065be855916e2083400880750082003c5bd80470f76069434c81af03720334277811f071900265be80770032022c6fc802d045e1c8c0548b73003a38343278dab1b7e34dc161804f05f6004403a8f9916e21a3c164800f004a06b44538d2301963c5c0248b7d0ab20834008807500822dec497828f028e07bc00485c3074617440d283a90cc50126796804908da011a024cb7116fa08347d580110082069434c802b019a02b476d83e111920292023cb7d0ab2003c19283bb0cc614b408181a900260e2c35940378d3211b40cc402d914e00645bd80110e6a10940168019015500b606b88f900ea002a012c019015600444538b7b01ae009439a842511f2020c03a801e804b2df45b88036803b0064008806f003a2dc45b9801916fa229c39a8ab102ce088200ec01916e6004400e86890e5a01ba00ecb73114e2dec0088007009a2dcc0f3801d0036004400c82c916fa059c2ad820116f600941da83b7010200b404a8099008e108c21287350091013602680d680972dcc02e8b7c80931cec39e887901ea014435c804a805b11b42e886990059011e00883b70a9a1a6406c86108027004439a801316e221e4056402f80be19f4047401980322dea007cb7b001e0066050888c801f2df4007801916f62de4433802f16e22ac439a807f00c61ef44e5889d05a6047c46d827c80332de40178b710e6a2dec06a89cb113a0302007c02f16e21cd4007868d0d16229c0ba400f805e36a438d8b710156003c6fc80b9010e1bd47cc873507fe00645bd8011008e012476d828f08ce109445380071e5a34dc7d58dbf01ae383407e82c308f218f43278f1701be19cc17d80a4809302ac5bd828f0091011e0178b71008e004415d8b7b054e15fc2ba80b101261f7a024c04708c20122031c02f16e21cd4346868b136a05d2017c011005e2de402082c900c610b40464063805e2de4008808300ea01e403187cd16fa01240054063805e2de400882c903fe01f40208b7b017a0a52024c44d095500be5bd8011155e2df403380d51396227401784e9023e018c2ac808b0592033c50e842f0ec606e436d89bb0ad61f34228884f064a083c47b8049024e053404d40cf8022019c44e806305922abc08f8b7b005e03545be8105026a2dcc0d3820d0002026e3c7810080cf02ac44a8063955e019c09a8b7b0fda047c5b9809b00c501e600880410592033c216808c80b71a54487805b00f103661a9802c80631024202803081832de40608b7a80ff2de444e807f16f503565bd868b127a10aa067c2c903fe0a3c5bd40bd8b62273c07240ad96e205443cc402f913a00ba048c70300d101360268090812f21e439a81b4812311444fc838080df024400f400796e62df40678083114e2dcc5bd806f01aa24bc4f88219000e270c5bc85b1012e24bc45380ac812f12145b88025008203dc2778aa316fa084c2ad8167017901be041806f0aba0ed404b40bd8f5e031416540ad8c1e2df42ad816701b60e2c39a80ad0179025e04b844501b101be041855d16f62dcc45380d708ce01bc39683bd003d037e1cf80050b4d03561478b7a819f020c1ef82010275032e69b86ad0489020e5b98b7b16fa019c04180ed00b9004e39a82c916e10036009800c80f7004435984970a2a) (ReplayFast.packedGroup 4 0x88001114e02d45b9801100060b7c002853c80072dd40018b7a80030004041400580020192001c783000300445b980030e1a0002001cb730412000c01980050b12067400586ef001a02fc5b98b7d0ba20182002c00316f201fc019820916e614d4034807516e2067c00f88e306d1000e5b980110006007c00a8008800700445b980030a6a2dc2001c00f0b122dec00189f9000a24f449c88a7002602ba002cb7b001e162400180ab01ce229c06e80130bc623cc4044003801e1624558801116e6022c05a8017000e2dec055892f096638ec0458df900ee36fc69b81290e46071c053800516e6003c2c480110a6a36a416180c905a202d41cc82bb1e2e3e6400180ab0229000e1f1882d01a6000c1558021028204ca003c8a7089a001c0134017802208245b98069114e030a009c0ab143e287435589f901ad003e008820916e602d4377400b96e608242c4800a80073ef451c8002801701ac3774009841201d4048400796fa140c2ac832910a60574294807a8003002c008800116f22abc5bd889d082e010c00c800f00220024005801b000e2dd45bd800116f2219c557889d139605540e18641023e1cd416980ef018d003e5b8801100ea2df42ac8b7302ba008c00782c902a2172c04b80710716))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400086008008000000040000000000000000010009000000820000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400086008008000000040000000000000000010009000000820000080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400086008008000000040000000000000000010009000000820000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 59, 84, 87, 100, 174, 207, 219, 229, 230, 235, 250] 0x400086008008000000040000000000000000010009000000820000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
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
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j11.mp hpred)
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
