import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x112a23)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c23746d8cd)) (.fork (leaf 0x19a2744680d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1b235c6a8d3)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1d439865) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1762b45582b) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1422644a889) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xced96242)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xda1ac2682d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x72064)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1aa2644a893) (leaf 0x13b846))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xbfd782ee)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1f23646a8c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10d613424))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x2023f44087d)) (.fork (leaf 0x1de2bc4782f) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1da3946686d)) (.fork (leaf 0x17a2844e895) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xdcdb224a)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 8 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da344668cb)) (.fork (leaf 0x1d21a432849) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1822844e891) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x14224446889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xb6d66234)) (leaf 0x3d05e0b816a2904a034)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1be35c4b857)) (.fork (leaf 0xee1cc33837) (leaf 0x1328b4))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x20230440841)) (.fork (leaf 0x17e2c4578ab) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d239c72869)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xd5da4346)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1bc3384f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xa611421803) (leaf 0x15222414809)) (.fork (leaf 0x1622a453889) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1de3a4738e3)) (.fork (leaf 0x16e27c4c897) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xc758723e)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b634c6589b)) (.fork (leaf 0x11e23445883) (leaf 0x13583a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1da394568a5)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227c4b81f) (leaf 0x146685508))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12789e)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 1 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 6 5 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d232462889)) (.fork (leaf 0xf21a433849) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x10ea1b)) (.fork (leaf 0x1822844f891) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15e27c4780f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb2d5e2ba)) (leaf 0x1ea2d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ee3646b897)) (.fork (leaf 0x102175) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd212423809) (leaf 0xda1ac1682b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13e2744d88b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xd259d338)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1a233464851)) (.fork (leaf 0xe21bc3582f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ca38c52865)) (.fork (leaf 0x16a2744a815) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc357f2fc)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1f63746d89b)) (.fork (leaf 0x18624c41803) (leaf 0x110619268))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1ea3545a895)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023c4768d1)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1438d6))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xdf5b736c)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(prev h 13 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1da3346584d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf15db256))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x4e01c)) (.fork (leaf 0x1c62cc51883) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x2023846f8d9)) (.fork (leaf 0x16625449883) (leaf 0x13a844))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xbbd702de)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021e43b875) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb215c2a853)) (.fork (leaf 0x1de2c45788f) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x17627c4d81b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xd9dac248)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ba3646a895)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xca13424845) (leaf 0x13a2540e815)) (.fork (leaf 0x1d22e454889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d239c53867)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xcad8e240)) (leaf 0x1f62ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x19a2444688b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1722dc5a8b3)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xe45c124e)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b232463889)) (.fork (leaf 0x1d21a433865) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822844f89d) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13e2444788b) (leaf 0x1378be))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xb0d5a2b2)) (leaf 0x1722d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1be3646b897)) (.fork (leaf 0x1ea1d439855) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xda19416825)) (.fork (leaf 0x15a2ac5288d) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee39c53867)) (.fork (leaf 0x1b22844c889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xd0d9a244)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2102202402803004)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1da39471865)) (.fork (leaf 0x16a2744c895) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x11e80c)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b23544c859)) (.fork (leaf 0x20220430841) (leaf 0x10e615428))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1da3345688d)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e23bc738af)) (.fork (leaf 0x13a2544681d) (leaf 0x14267d284))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x12681c)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 0 2 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 9 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x19a32c6288d)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12b826))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x5)) (.fork (leaf 0x16629451883) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1a228448889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xb8d6a236)) (leaf 0x3d05e0b816a2c852034)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xee19c2b837) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xde19c27847)) (.fork (leaf 0x1622bc5388f) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1d239c54869)) (.fork (leaf 0x1b627c4d893) (leaf 0x141852))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xd7da8248)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021c436869) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x13a2340e80d)) (.fork (leaf 0x1722a452889) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1de3a473867)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x120810)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b634c4d85b)) (.fork (leaf 0x15623c45883) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ee39c5b8a7)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ea3545a875)) (.fork (leaf 0x13e26c4b81f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe35bf24e)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 2 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d21a433829) (leaf 0x12a824))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1c22844f821) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ba3546685d)) (.fork (leaf 0x12223c46889) (leaf 0x11de34270))) (.fork (.fork (leaf 0xea15429815) (leaf 0xb4d62234)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee35c69857)) (.fork (leaf 0xfe1dc39867) (leaf 0x106605262))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1622bc1882f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1762744d893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xd45a1246)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e234466851)) (.fork (leaf 0x1de1bc35867) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x115195) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x11f80e)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1be36c6585b)) (.fork (leaf 0x19224444809) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x14227c4e89b)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x145683504))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xe05b9370)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 13 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x19a3144684d)) (.fork (leaf 0xda1ac3284d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x5b036)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023846c8a1)) (.fork (leaf 0x1a625c49883) (leaf 0x125643484))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbdd742e6)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b235c4c859)) (.fork (leaf 0x102a03) (leaf 0x10c611266))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1b235c2c857)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1422744d895) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xdbdb024a)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x130830))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xee15c1b817)) (.fork (leaf 0x15e2b45588b) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee39c718c7)) (.fork (leaf 0x13225c4a889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x121892)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x15a2744888d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1da394668c5)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe5dc4250)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x19231c62889)) (.fork (leaf 0xd219c32849) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x14227c4e899) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1be36c6b8d3)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1be3646b8c7)) (.fork (leaf 0xea1cc32855) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1422741081d)) (.fork (leaf 0x1762bc5588b) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1de39c53867)) (.fork (leaf 0x1b22644a889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x122814)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xda1942682d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x7506a)) (.fork (leaf 0x16a2b452825) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d239471865)) (.fork (leaf 0x1aa2744a893) (leaf 0x128649276))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xc0d7a2f2)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1f23646a899)) (.fork (leaf 0x2022043c841) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1422744681d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xdd5b324a)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1a23346584d)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023fc778df)) (.fork (leaf 0x14227448821) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1a224446889) (leaf 0x1398c2))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xb7d68236)) (leaf 0x3d05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xee1cc2b837) (leaf 0x10960b264))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xea1942a845)) (.fork (leaf 0x1de2c4578ab) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23a473869)) (.fork (leaf 0x1b62744d81b) (leaf 0x13be70280))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x124818)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b635469893)) (.fork (leaf 0xfe1bc2782f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1d22a453889) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13065927a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xc7d8830e)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f636c6989b)) (.fork (leaf 0x15623445883) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x17e2dc578a7)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14227c4781f) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe2dbe24e)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 2 2 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d234464889)) (.fork (leaf 0x1d21e434867) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x110a1f)) (.fork (leaf 0x14227c48821) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x11018f) (leaf 0x138840))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x11a804)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1b235c4b857)) (.fork (leaf 0xf21dc39837) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb212422809) (leaf 0xde1ac1782b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1408d0))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x123816)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1c234466851)) (.fork (leaf 0xde1ac3384f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc4581300)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x13224444809) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1be35c4f897)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023c4688b1)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xdfdb836e)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 13 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1da344668c5)) (.fork (leaf 0xe21b43582d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x5602c)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x2023846f8a1)) (.fork (leaf 0x13625c49883) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xbcd722e2)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1b235c64859)) (.fork (leaf 0x1021e43a869) (leaf 0x133836))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xee1cc2b853)) (.fork (leaf 0x1de2c45782f) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d239464869)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x12589a)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ea3646a895)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xca15426845) (leaf 0xbe15c0f817)) (.fork (leaf 0x15e2b4558a3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1de39c718c7)) (.fork (leaf 0x111197) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xcbd9031e)) (leaf 0x1f62ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x19a2744688b) (leaf 0x115623444))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x17e2ec5b8b3)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1be27c4781f) (leaf 0x14585a))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x128820)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1a232462889)) (.fork (leaf 0xe21a433829) (leaf 0x1298a2))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x14227c4e821) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15e27c4888f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xb1d5c2b6)) (leaf 0x17a2d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1b235c63897)) (.fork (leaf 0x1ea1d432855) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xee19c1b827)) (.fork (leaf 0x1622b44682d) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xd1d9c244)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1c2344668c9)) (.fork (leaf 0xe21bc35867) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2402803004003004)) (.fork (leaf 0x16e2bc548a7) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea39471865)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xc2d7e23c)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1f63746d8d3)) (.fork (leaf 0x14622c41803) (leaf 0x1348b8))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x17a2d44e895)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1de39c5786f)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xdedb624c)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 0 4 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 13 3 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ba3346584d)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x7)) (.fork (leaf 0x1c629c51883) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1141df)) (.fork (leaf 0x340580a012223846010) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xb9d6c236)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xda1ac2684b)) (.fork (leaf 0x17e2c45788f) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e23a472869)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xd8daa248)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b635c69853)) (.fork (leaf 0xea1cc29833) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xca15422843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1722c454889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee3a473867)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xc9d8c240)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f636c6585b)) (.fork (leaf 0x1962ac45883) (leaf 0x114621440))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x17a2ec568ab)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13e25c4781f) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xe3dc024e)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 2 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b63346588b)) (.fork (leaf 0xf21a432849) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1c22844e899) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x16224447889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xb5d64234)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be35c63897)) (.fork (leaf 0xfe1dc39837) (leaf 0x107607262))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xee1cc1b833)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1762744d88b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xd55a3246)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xde1ac2782f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x12222408809)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16e2644b893) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xc658523e)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f637c6d85b)) (.fork (leaf 0x19226444809) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1f636c5d89b)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14227c4b88f) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xe0dba372)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 1 5 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 6 3 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 13 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ba3344684d)) (.fork (leaf 0x1da1b435865) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x6704e)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ce394718c3)) (.fork (leaf 0x13a2644a893) (leaf 0x126645274))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11d88a)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1c23646a899)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023c440871)) (.fork (leaf 0x15e29c4782f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ba2744d895) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xdc5b124a)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21d439865) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762b4558a3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ce38c63867)) (.fork (leaf 0x1722644b889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xcdd94242)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19a2b44888d) (leaf 0x11762726c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ee39c6b8c7)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1101f7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe65c5388)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 15 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1131c7)) (.fork (leaf 0xf21a433865) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c23746d89d)) (.fork (leaf 0x19a2b44680d) (leaf 0x11862926c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1ba36c6a8d3)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1d439855) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762bc558a3) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1722644a889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xcf597242)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfa1b43282d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x73066)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1d2394718c5)) (.fork (leaf 0x16a2744a893) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xc05792f0)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b235464859)) (.fork (leaf 0x2022043f841) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023fc4087f)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1da3945686d)) (.fork (leaf 0x1ba2844e895) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xdcdb2362)) (leaf 0x17e2dc5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 8 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a23346588d)) (.fork (leaf 0x1d21a432829) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1c22844e891) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16224446889) (leaf 0x139842))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x11b806)) (leaf 0x3d05e0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1ee1dc39867) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd613425843) (leaf 0xba15426845)) (.fork (leaf 0x1622bc5588f) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e23a473869)) (.fork (leaf 0x1762744d81b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x10615d) (leaf 0xd65a5348)) (leaf 0x17a2d45683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b6354698c3)) (.fork (leaf 0xde19c2782f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x19222424809)) (.fork (leaf 0x1722a453889) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xc758730c)) (leaf 0x1f62f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b634c6585b)) (.fork (leaf 0x13623445883) (leaf 0x1358ba))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ea3945a8a5)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1be2844f88f) (leaf 0x144858))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xe25bd24e)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b234464889)) (.fork (leaf 0xf21a433829) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x10f1fb)) (.fork (leaf 0x1c22844f891) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c23746a8cd)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xb355f2bc)) (leaf 0x17a2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ee3646b857)) (.fork (leaf 0xf21dc39857) (leaf 0x105603262))) (.fork (.fork (leaf 0xa212422809) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x17627c4e89b) (leaf 0x140850))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xd2d9e33a)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1c234466891)) (.fork (leaf 0xfe1bc35867) (leaf 0x12e82c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc3d802fe)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f63746d85b)) (.fork (leaf 0x18628c41803) (leaf 0x110619430))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x17e2dc4f897)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x2023c4768b1)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x144e82286))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xdfdb824c)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 13 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x19a32c4684d)) (.fork (leaf 0xe21b435865) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x4f01e)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x2023846f8d1)) (.fork (leaf 0x1a625449883) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xbc5712e0)) (leaf 0x1ee2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1021e43b859) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xea1cc2a853)) (.fork (leaf 0x1622bc4782f) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23a472869)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13e675282))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x12581a)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1b235462895)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x10d197) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xcb58f240)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x15a2744688b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x17a2ec5a8b3)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1be27c4b81f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xe45c1380)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d232463889)) (.fork (leaf 0xe21a433849) (leaf 0x129822))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1c22844f89d) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x15e2444788b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb155b2b4)) (leaf 0x1ea2e45a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be3646b857)) (.fork (leaf 0xfa1d432855) (leaf 0x103e00260))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x15a29416825)) (.fork (leaf 0x17a2b45588d) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b22e44c889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xd159b244)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x10216d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x610a212422843084)) (.fork (leaf 0x1161a5) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea394718c5)) (.fork (leaf 0x1aa2744c895) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x11e88c)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1f637c6e8db)) (.fork (leaf 0x12622c41803) (leaf 0x134838))) (.fork (.fork (leaf 0xde14427847) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x12689c)) (leaf 0x2023045c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 9 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x19a32c6284d)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x85)) (.fork (leaf 0x1c629451883) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1121df)) (.fork (leaf 0x1a22c448889) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xb956b236)) (leaf 0x2f05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xee19c2b847)) (.fork (leaf 0x1622bc5382f) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1e23a4728a9)) (.fork (leaf 0x17627c4d88b) (leaf 0x1418d2))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xd85a9248)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b635c69893)) (.fork (leaf 0xee1d439833) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1d22a452889) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13e84c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x120890)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f636c6589b)) (.fork (leaf 0x19623c45883) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1622bc568ab)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1be27c4b88f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xe35bf37c)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(bitC h 46 1 2 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 2 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 14 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d21c434865) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822844e899) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba3344e85d)) (.fork (leaf 0x14224447889) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xb5563234)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ae34c4b857)) (.fork (leaf 0xfe1dc39857) (leaf 0x106e06262))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b62744d893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xd4da2246)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a233448851)) (.fork (leaf 0xfe1bc3584f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x18620c21803)) (.fork (leaf 0x16e2bc53827) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13e2644b893) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x11f88e)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1f637c6d89b)) (.fork (leaf 0x15226444809) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1be36c4f89b)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14227c4d897) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xe0dba24c)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 1 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 13 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1da3746684d)) (.fork (leaf 0xda1ac3282d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x5d03a)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11d80a)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021f43a86d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x20238440861)) (.fork (leaf 0x1de2bc5582f) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x17a2744d895) (leaf 0x142854))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xdbdb035e)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1308b0))) (.fork (.fork (leaf 0xae12423843) (leaf 0x4207c0e81b)) (.fork (leaf 0x15e2b45582b) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ee39c71867)) (.fork (leaf 0x1422644b889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xcd593242)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x19a2744888d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1ea3946a8c5)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3ec3f87c0f71e43986b076)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14c691520))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xe65c5250)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a232463889)) (.fork (leaf 0xd219c32829) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x2023e46c8b9)) (.fork (leaf 0x14227c4e891) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x10f18d) (leaf 0x13783e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1d239c728e3)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ea1d439865) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x14227c1081f)) (.fork (leaf 0x1762bc5582b) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ee39c63867)) (.fork (leaf 0x1722844c889) (leaf 0x13766727e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x122894)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1b42682d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x79072)) (.fork (leaf 0x1ca2d452825) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xc157b2f4)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1f23646a859)) (.fork (leaf 0x20220438841) (leaf 0x10e615266))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1da3345686d)) (.fork (leaf 0x17a2844e81d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xdd5b3364)) (leaf 0x17e2bc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1da334658c5)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c22844e821) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16228448889) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xb8569236)) (leaf 0x3d05e0b816a2c84a034)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10960b414))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xbe15c27847)) (.fork (leaf 0x1622bc5582f) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d239c64869)) (.fork (leaf 0x17627c4d893) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x124898)) (leaf 0x17a2d44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b635469853)) (.fork (leaf 0x1021c437869) (leaf 0x12f82e))) (.fork (.fork (leaf 0xca12422843) (leaf 0xba1340e80d)) (.fork (leaf 0x1622a452889) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1de3a4738c7)) (.fork (leaf 0x16e27c4b893) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xc8589310)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f636c6985b)) (.fork (leaf 0x13623c45883) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1de39c578a7)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ea3945a875)) (.fork (leaf 0x13e26c4b88f) (leaf 0x148689288))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe2dbe37a)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 2 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1d236464889)) (.fork (leaf 0x1d21a433849) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1121fb)) (.fork (leaf 0x1822844f821) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba3546689d)) (.fork (leaf 0x11318f) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xb4561234)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ae34c63897)) (.fork (leaf 0xf21dc33857) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1622b41882d)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x13e2744d81b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x123896)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e234466891)) (.fork (leaf 0xde1ac3382f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x10e195) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc4d82302)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x15224444809) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ee35c5b897)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x145683286))) (.fork (.fork (leaf 0xda19422825) (leaf 0xe05b924c)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(bitC h 60 1 2 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 13 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1da3346284d)) (.fork (leaf 0xfa1b435865) (leaf 0x12c828))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x5a034)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x2023846c8d1)) (.fork (leaf 0x16625c49883) (leaf 0x125643274))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xbd5732e4)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1f23646b899)) (.fork (leaf 0x1021e43a859) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1b23542c855)) (.fork (leaf 0x15e2ac5382f) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d239454869)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13f677282))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xdb5af24a)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762bc568ab) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1de39c71867)) (.fork (leaf 0x114197) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x121812)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x19a2b44688b) (leaf 0x13683c))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1ba354668c5)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1288a0)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b232462889)) (.fork (leaf 0x1d21c434867) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3f43f87e0fb1e43a85d07a)) (.fork (leaf 0x14227c4c821) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba36c6685d)) (.fork (leaf 0x15e27c4788b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb255d2b8)) (leaf 0x16a2cc52895)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b235c63857)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x131832))) (.fork (.fork (leaf 0xb212423809) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1da2b45288d) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13e2744d893) (leaf 0x13866927e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xd1d9c336)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e2344668c9)) (.fork (leaf 0xe21bc3584f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x640a813024043084)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13c848))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xc357f23c)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ba36c6989b)) (.fork (leaf 0x18622c41803) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ba3544e895)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x114a27)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xdf5b724c)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 125 [126, 127, 121, 117, 93, 61] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 13 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1da3346588d)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x87)) (.fork (leaf 0x1662ac51883) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x116a2b)) (.fork (leaf 0x12e25449883) (leaf 0x12363f272))) (.fork (.fork (leaf 0xea15422815) (leaf 0xba56d236)) (leaf 0x17e2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b235c6a859)) (.fork (leaf 0x106a0b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xde1ac2784b)) (.fork (leaf 0x17e2c45782f) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13de74282))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xd95ab248)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xba1540e815)) (.fork (leaf 0x1d22c454889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d239c638a7)) (.fork (leaf 0x16e27c4b817) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xca58d240)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1b632c4d85b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x17e2ec578ab)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1be2fc4f897) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xe3dc037e)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a2334658c5)) (.fork (leaf 0x1d21e434865) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1422744c821) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1a224447889) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xb6565234)) (leaf 0x1ea2f45a895)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ee37c6b857)) (.fork (leaf 0xee1cc33857) (leaf 0x132834))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622bc558a7) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b62744d88b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xd5da4246)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ae354698c3)) (.fork (leaf 0x1de1bc3584f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1322240c809)) (.fork (leaf 0x15229c52889) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ae2644b893) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xc6d8623e)) (leaf 0x17a2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f636c698cb)) (.fork (leaf 0x1922a444809) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x17a2d4568a5)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1be2844f897) (leaf 0x146685286))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12781e)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 1 6 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 6 4 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1da3344684d)) (.fork (leaf 0xfa1b43582d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x6a054)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ce394718a3)) (.fork (leaf 0x16a2644a893) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xbf57723a)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1c23646a859)) (.fork (leaf 0x1021fc3b86f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x2023e440879)) (.fork (leaf 0x17e2bc4782f) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1da394668ad)) (.fork (leaf 0x17a2744d88d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x10218428821) (leaf 0xdc5b1360)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21d439855) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762b45588b) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ce38c53867)) (.fork (leaf 0x1b22644b889) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xce595242)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11762744c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ba36c668cb)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1111f7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe6dc6250)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 8 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17dc56c85f88673166c2e7432f9476074410a4329820e053c0c541318262061a192c17503150c6e10c8a3a85c70b8c51f43198fd6210a10ac21514750c4e3db878285bb0b7451e4311946224342d085ce810302042a98a3e861f0d941b08188860f28ec0ec821485ff174c51842e7923a248452942e191520b82172c90711fe294a171c16d10fa0b86456818a85bf175c51842d394860b463668ae70d8d0b264f48476858f129423742c190be21840c342bf88de0af61858309030905b651f887902da21f215cc4890e450aa618082ff03090a8617182e903110a6675f8ece83ff07fc697429783fe34b214ac1ff1a550a4e0ff8d28852307fc69341b18362310a147c1b118810a360d88c3e851706c461e4289836230ea0e1c1c318690a1e0e18c32850b070c6184283838630ba13fc1c31859071e0e38c1684f7071c60a4271838e304a137c1c7182109ae0e38c0e84cf002c603426183f22eba12fc1f9175909760fc8baa84b707e45d4425983c22e320f5c1eb16f9095e0f58b7a83e307c45b7420183e22db20e6cb5f040207345a8425584022d32129ca2f100109465158648848328ac2aa423b945e144a11cca2b0a0908ce5198091045b0ecc080422b860e0612111c45f1486193c365421b8c22184c52942138fe2267440c420f831e151c432853a820b0414519420d9a82350c104c28b147907fe69180011a4907ce3a387490e961d340c5885310ae294a0f2c07d00f1078e5c28b87039f154451b40958ade025451c41c79816064460641c3985230ac0dfc65d148506c661b8195187103362d180cd147503b65fb8bf517922a145e5409997be03b45f0400b80162fc45ef8be101ea002c0fb81f917e202645cf8baf1782002c0fc81e117e202645f98bd717b22f245e58bbd175a08245ce40f597662a0c5da409997c22f7c5ca8a77172d002e106809903f22ec40fb8ba303e62e4c0f58b8301ea06fc0e181c7039e06c40058ecd1d962c4a005c00b164106c60d88b2e839f078c59c41c7839e2d1a0e1c1c716ad06fe0df8b6681eb07945ba409983f207dc0f081eb03e22f145e38bb3176a2ebc5cf8ba1172a2e5c5c78b7d16de03d40e681c3169e2d445a58b3f01322cf207acb5f16b22d6c07a81fe841b07e40fb81e117b62f745e48bcb040a2f045d78ba104132e345c28a71170d08165e58bc9176629fc5da420184022cec0c68b3c8403070c59f41ff8bce28ca0fccba503262e9a0fbc1e103e62e420f0c1f703f207840e681c316c22d8c5ad8b4f16a22d2c59f8097167907e60f88b7083ef07ac5bf41f383e607c40f28b7283e707ac5c041f196d2000c5b541eb96ee063c5bc41e5837e07845b241bf838e06fc5aa41c7839e071c5a241cf83c6073c59b41e383c607947658ec9162107960058b1e83c706c459641e1837e07345a941bf838e06fc5a141c7839e071c59a41cf839e07847648ec7161d07860058b1c839f06c459541cd837e070c5a041bf838e06fc59941c7838e07347638ec5161907360058b1a838f06c459441c3837e2cc40e181c71d863b0458441c780162c5a0e1c1b1164906fe0df81c31d8a3b0c58541c380162c620dfcb27036328b4591400b94522c52004c0091586002a0d7c0091582002a0d6c009157e002a0d5c009157a002a0cec0091576002a003c0091542002a002c00514c6001a0cac00514c2001a0c9c00514be001a001c00514ba001a000c00114b6000a0c8c00114b2000a0c7c00114ae000a0c6c00114aa000a0c5ca2f1456293a0c4ca2d145229320c3ca2b145e292a0c2ca29145a29220c1ca1f0015060650e800a82ff2814005417d9272002a0bdc937001505e649a800a82ef24c40054175902e001a0b9c815000d05c6409800682df2044003416d901e001a0b5c80d000d05a6405800682cf20240034165900e001a0b1c805000d05863ef800282bf1f6c001415d8fb2000a0adc7d1000505663e6800a82af19c400341558cde001a0a9c66d000d05463358006829f19a4003414b8cce001a0a2c665000d04f63318006826f197c00341358c62000a099c62f000504c63158002825f18a400141198b16001a086c589000d041e2c3800681fb161400340fb8b06001a07cc57f000d03de2be800681e715ec00340f18af2001a077c539000503a6298800281b714ac00340d98a52001a06bc527000d0356292800681a3148c00340cf8a42001a062c51f000d029e28e8006814b146c00340a38a32001a050c4ed0005027e2758002813b139c001409b89ca000a04cc4e30005025e2708002811f001c26f80048107001c26e800480f7001c26d800480ef001c26c800480eb001c26b800480e7001c26a800480e3000c269800080df000c268800080db000c267800080d7000c266800080d3000c265800080cf12ec0044065896e0022031c4b3001101861df800880af0eec0044051852a0012023c28f0009010e12f8000807b059c002403b82c6001201bc15f000900ce053800480630294002402f81420012016c09d000900ae04d800480530264002402780ee0002012c0670009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x137639e8a3889b71c9c51b44d98e4a28da26bc73f1471135639d8a38800f001c3e74335866a28fa269c0010fc113464ab8a40899f263452144cd932a290a265c98f148506b60d68a088993262c52144bd9326290a0d7c1af0979038e0718a30898f173c51844c58ba228c2261c7851475130643f8a3e897f21ec51f42638002098a1e0c093145e15c209cc19102710cde19b8a3e867b0cf451f419d833a0f0225dc1950ce5039e0738a3081c3038451840e581ca28c201ac18d00690f961f28a40834f069c51a41a1834228d20d1c1a3146906960d28a34885b10b45224427884e2912215c42b148910a62148a448973064431941f583ea28e216bc2d7147910be2178a44896f256452044b592b62902259c95d148112c60d78a1a85ab0b5451e40098012289a257c787147512ae3918a368953254c5204103820628ca080c1011465129e2388a46843b087451d4219843228ea251c5fd146512860c7853a893f1804519449d8bee28ca24cc5ff1465125e3c48a3a892b17ec51944738f0628ea138c77f147507c600484c0809b013451a40f584e203d45ff8c0117ee2fd4076847301ea2ffc0768bf517ee30043068a3317c22f945e781f1176603345da44739462045c5198bdf17ca2f3c0f8825d976616cc5da40f588e609745f08bdf01ea09745ef849708e612540f88bd1176e096c20c81e304ae08042268255169229a45a5449784ba2f7c2398a3117962f3c24a81f081eb2f245e780f503e112565d980b3176912466f183c31bc9123e51d878115de1e120cfc19f1469122615582b10309030e06480c30309121e51887930a9e0bfa240c8f115fe23da23ec009098111ee45e88c514a511362268b5c84bb09745f4443988723a4a23ac4391d2111ce12e8bea83c7078c5c4441988322e62236ca39012209340f7446b946e1d2c3934469947e0e443fa888085d7364c1758d9488cf332c3a78ccc88c7378c4578de488c30acc15688f288bf1b9c0e4818b08b300140c444579a12090c683445599b2336c6658ccd197e2a7c65b4453917e294a06fc7391471037651880df14f60372228c7b70efd109600082f708210d8e2d7877e86bf117c51e42f3885a2ab421242db9156229c529424b88ba10c2121c7bb1476090c1258a390f8a28ca133ca3b044a085a12fc1db03b2061212cc56d0bed081632c86c283f3033c06c884083ef0b6c51e41e1831a13ba0e3ca370e562b8c39341c38c761c8a0d8ca390ca21d2439e410b90ca218c0c341059466041453a810a81d70d8c1af8a5081a7364c1798d94813323d458188f08017114422981b1038607ac61381c704be096400581e103ee07e46038bf518122ecc1028099176a2ecc5fb8bf5170a2e1c06985b9146102665c68ba101322ed45d98bf717ea2e545cb80eb0bb628ca04ccbaf173a2eb45e18bd701322fb212cc259177a099c0768bd284bf099c076825f17ae2fbc0058c0888a73114628445198c6315213dcc45189d07ae13d845104ba2fbc0f5825f17b11146602825d17d22f7c5f08c0317ee2a1c5fa425d83d62f545e9820503e307345dc41eb839a09645df41cd84ba114422981eb03e211340e6445383c62e2a228c419173511362268a3316b614445ac444d96b2017c5ad444b9a2a001c68b44499a9e00146a844479aba0acc6af44439c220df4709443d887a290473889c11cdd10f673783d11ce110e65238e8f07f63a3220eceaf035e3ac2130ceb700123ae212fc2591786098420c81f7173d096612f841d03c6096220ec4191739078e5c28a37170e078c0408a3083df07bc51c441b947219643d9874088332e540498b96882f2fd45fb86250c3e062a20ac81d121a13d4421441383260622208c2810556098a207ca4102d2058c4a9440d82c6062a205c9151226294a204c3fb08f1101e3948a36880b395420d8e568807036c0c544019482256457d895a87ff21dc51f43fd8e4228da181cde31bca0ea44638a3e84570c0c11543fb890e0fdc52043f988ea291a023c351008e0d5a09bc13702961b121fbc9e7146d0fa651985fb07d20fd6303818a87e72914220842687e3175451843ef816a02e40c243ed886a10fc52843eb90a2216c0c542b3948a0acc51e43e9946617ec07985f687cf21e451f43e392aa29021f0c6210c46294a1efc99f133626644ce818b0c36187452943db9caa268472b43d985c20d4c1ebc8c31192062a1e9c8f915ba23ea0bec15902fa294a1e8c43d14890f3e522842d155e109a1e6ca3b048a08621a2c2f90689017e02f8a3c87971c1c38283c99036061a1e3ce95095a3a5a1e2c65914850f0e45c88b5031500e601c8a3485b30b6451e43bf98fe3252084c10914650ef64408a3e842f085c51d422388ba088a1ddc42514890ee673f81ab1d010ed654d8216864b03e419243a99bc60d9c6f243a39caa395c4d389a90315025617c84748127024c04a8a32874336dc6e6439f9c3a067470f43879d320e1a1cbcab308ed0e563a18a3886830d04751438786823a821bfc99b1332294a1bec3b5147905864c88a4282630584098437b86f617f20b7c16f02e621021bdcacb0bfd0da63fa8a3e83bb28e40ee836f146d09de13b836886df1d243a143698ff229021a3c58f0a750d16242847286871bfc319433f93ee0cfa1a0ce9d035a3a7a19dc33b14650cfe32c87388677) (ReplayFast.packedGroup 6 0x163651d82450429016e02d858c865f08fc19746378ade38bc31786339c7a18c67268e5c8c5f110c14b834108ea09ec1c3828e879b28ec11283cc83bb074451c815715ae0772316c74b031518ae6548cbe8c53153444146238002061a06cca3109f621142f880d9159a0fc2310c543094113c61f181510965078627881e082af28e4326874909bd05160ab814509bd187624f8ad50929186e3fa80d590860354425461389f6181c1f84611948a10ec1e74563946618142b184a283bb07440ee8a388c0710ec1254601947e1fd44f283e68bf717ec52245ff8ad212822fec44f086117ee22e83ba83bb19340ee45f9947219642b689f701bd0fde4f483f7147d17de51f854d0b8917c606c80d5098917be25580fb080d17a651886050a920bfa2f3ca410b1e17022d1c5a3147117862e783508bb711bc2ebc4a5147102de05b80bb030917560c385d103c104b632884de825704b40958a508ba713d40f045d18d0a1a0c0c345cf8126024424e4007821a046400345cd947e151c4f285c48b9716bc51887930c0a152448682fe8b8f29044f287f509a1171651f87f50af9170e518854b0c0a0bfa1b7ca390ca20dba2e0ca41096612d43f885bd8c82062a26cc64109b116ee49e893f030d16e63f584d28b4715843a58591872a2ba426b458f933a267c0c5455b8ab610420e7c1cf146109a613482628b1b00fc05d80348b17291c252846f0b13075c0ea8184837306d40dc830e8b0f089411884c28b0b06d40dc81888b07032c1d68380891b08f4112821e87ef0fdc2468a40873b169c25042b7873a246451f42b5856a0adc0c245819bda37bc1d4857f9bae36ec6e2457d947e24141f340e794761a142db827081c328c40738a6f01c115ee6e08dd88af337046e945759b3236ba2acc20d1b05147e6b78d82889735bc6c444478896111a28dccd119cd14666688cec8a27113465d4505994a32ea281cca5198110f621e8c9484d709ac638445798b231c2224c26b18d50a4662c8c6a85070a0c28d8dd485070a0c28c8dc28507095c2898db084af095c22b8d9a84af08342248d84841b083412b8283052234e2106c20d1ae1095e27f82570a0a33fa27fc4fd0a0633a227ec4f909fe334a27cc44d09fa32f2226c44d09f2329a226c43d089a325a21ec289087a3202144c26b051231b20f2c18f00260aa40f2426b84fe09ac62d451786fa24a222fc6df0382117a1a1c683127e064432a863b0685145649785588873273c401441d939e145a20cca150a2907360e6851e840307345f28201083a2ff213fc1cd04fe10645f343b9877210e2221c443087115ce7288e628ae3394c730456f9ca239822abce311c8515567188e408aa7380414a45519bc237ca2a0cddf1be514ee6f08df08a73377c6f845379b6e373a29acdb91b9914ce6c78da48a6336446d2452f9b22369a296c28d1af507fe67981fe8a5733d40ff452999923372293ccc719b914966648cde8a473274658400b80163232290c00b1915147e5f2827e839b147c0e68bba8a3f2edc5e842619d4e0982147cea504c10a1e7538eaa84f73a9475540f581ea31d212ac0f518e5002e07a800b18ed07ae12a8c5c81eb147c13d828f050e03d40f58c248a3f0954630451d84aa317a130cea904c10d0674d834088733a2c21c44759d1211d21dcce6d0771110e73583b8852f399c14b42959c1e0a52149ce0d05250e7e705839f0886385a1cfc39f1c45146e6df85199b5a144e6cb84579b0211261068d6c851b34fc146428b9a7a0a2a142cd3b0509111e69b8282841b0a4422384491a6a08346a244498892354a223c4471ac107fe68281fe84df340c137425b9a02096a225ccfd04ad0a462828291089633ec22b8d0a8897112c68c450599ca140e66784ff997213f665184f99926113663e843d98d20a261358c5684ff2fec100426b883a10f4144827f183a2fe4135443d988a312220ecbe308332edc5e641e39696078a14ccb4903c5098614c8261083a3ad2130c2611d790a6614c8419083a3aca20cc2611d750ee61dc8e7d087a39d21dcc3b91d090a5e14b8e7b087a39ca14bc3b91d050a5614a84431c350a561cf8e2685270a4c2218e1885270e7c712428d851a0a4c1068d4c852711246ad428d888e35a2145c28b051a08346a5428d88923562145c4471acd0a16142828b041a3522145c4491aad0a162238d6485070a0c142820d1a8d0a162248d548507111c6b141ff83fe0a0c22b8d128507112c690426f852e09bc22b8d1084df112c68f425b852a096c22b8d0e84b7112c68e42578526095c22b8d0c84af112c68d425584aa0a3407a8c21050909566228c4c84030804145828304de307a100cc451895078e12d841903c6095c1008255089913de3238a3689e739dc1af8e78857f291c25282be88a7378c6f2830308a511a61c584688823063c2a0853a86c728ec3db8362811700042084079831e02ac045807889df016451e4479948e121423c43e1948e0be42428478868b0d1452343df9332266c1f083de868f063c1a341dd83a20772186ca47061a0b1a109c005042513b636f81c117ee2fd4307860d08be049c51842f385e62912275c5b50e02083a274c35b14ea0d52273c8f315b623ea272ca370e562b4439444e388f2291a054c193015111de23b8a4688df11bc52344e188f2291a26fc7411471))) (q (ReplayFast.packedGroup 6 0x1ca46fc839e8f772414230411b8236183451947b18e0e1c140c347a98042007c5fb8bf5024e046c518871514651e6e3d088f312121e6a178cd9305e236523d1c5bb0fce134a177cd951b260bbc51e42f185e228f23d0c86705f228fa3cfc8231b291e6e17c8a3e8d571aac1e4c81d07911e5e02e810288ef291c2538ab508ed1e4626b8ae509b90fde1fb8a368d131a242d28bb501da2f845ef8715015e2f2413f468994622f2c0598bb50d111dae2cd85430df61daa071c0e314611e2657883fc8f0f28e465a84670f0b32fc66a478394622f2c3444781852e18ce393863286e70dcc51f433f867e28e23bfc86910d6061a3b5c86b0ad61282020c00d054e01043b5445599b6115465a8cbe8eeb21140b5863d03150b6610e8a7d042907de51e81f7154e0b621bdc37b14651dce06380348ed706141f780348ed324244794313862628ea3b2cccb0e4233320a1c143146902ae05580ad03091cde2108a430312269c39b47639bda39746fe8e4d05261d863938e3c8ebf02443a0475b8f2a26f4258475981261d023aac54b03150cde2db85b5030d09ce51f8273066d04060808a7b020513de52084f709511d0e10484e88e830d5c5538354866f28fc19e8a6f066d19be3ff866e8e7f290c2668ae709951cf604883568e771e4c0e7c54f098d020604081ce81cf039c51d47398226042239bc00303151cd63ff84d28d57168448688f28d1f206c2dc41ef84861ecc51c809103dd181612184de81cf1ecc07341a3946a050c0d145ff8122040a0a1c14309ee2902059c0b30b6628ca2d4c84b01aa05c40c545218b5217fa0e9c52103a628e22feca3b017a1a4a219c4330bf90fd652381d1058d072617a80bd07561b320e0cc7918f607040e4818883430ecc0488350833f18141fa403b833e00ec0d044999466125456984988227044c08a8a5088e3291c24284708d1303b413f811717bd0c4e2d783128c6f06540c544f3947e1aac25f443d8b26125a15bc4f318ce28c43448bcb18aa10f214cc299056e38a46d18db51b3a1a3a317c299056e38a431b4553853218ba28ec2b70aa50e7e15b839e888f13cc28e420d8cbe111a0f1c4f30cbe078c1068d88850b197c14244fd89e6078c27e8cec8517197c145452d8cbe14b20f5c4f303d509ae0f184f304d503d627980f48ab3078c279865f0ab1144e27981e30a2513e627981e309f10a0e0f1865f09e60a0a12bc1e309e6197c12b8dae8893078c279844889ff13cc0f184fe8e5f078c27984fd19cd1cae27981e308790a2627981e3051109fe27981e304fd03b627981e301d9113627981e3089a3302291c00b0a45110e14c844287730a641dc429785320a5a2abce290aad1556714855485270adc1494295856e380c14a47299c5238b2393ce291c5d09de3fb8277147d00960cf8025034911462288a3a8e4b1154391cc9f19510fa651980770a1a0fa2390c7570eaa062a38fca370dee1d2c0e340e5946a08940cf40e381ca299407146ad948a11741dd437392121ab21b5c36b06e62942040c081146d1c565fb860d17e9080651f8dbd07520802385c23d04391b6672a86d91cad1c2640e890511e51bf66bf8a3d1b42368c37ac2eb1b0e35ac6b946f39b3a367c1758d6b0a3d1bbe1a08475070e1bba26ac4d515e2037a376c7b50e0e0732290c6fd146d09564d08a42801713cc290825518ce1984376800a84ab095400546618cfa314a279cc1909e6306460d8143146913ce52084f718350a662798a4483c7078c3448a310a020a6232fc65f0cc228fa15bce071c0a0adc378c91b14611bbe75682608ddb07ac07a46eb8b52159c25046e1815e1b2236cc9b7136a062a078ca3714721d2c23580f109ad0e4e1c9839b14a10f3651d80af07991b5e049856d06a91b561be892306b51b4e3f187fb09a5045e5fb811717e905a60b484bc8da329043f8884b02e612a2366c38b070116b62d485ad030d1b2602c803f807e00d2363c4a3014a12722e0ca41031617043f8817310951ade518860709f6184c305cacd09891826304860b14a5184e3098a308d6b28cc3028561093d1abe51f87f70d5b153c1f346ab959e0ef234ec697159a136234dca330c0a158425146999092212c28083d1033d0d1e2b3834689b328dc3a484d88d2f28dc3a48641080d0f464e083d1148105ae422816b10851a56255814f09b504f609e86c482d305a426446939476089418d4691948a10ec213403d807a0622347cdb30c6f372c6ed86368d1b0bb40c4468b8fca134a100cdc51bae37a20e6c56701bd03b60e680ed04011a2614c804d03c51a1e6b98d868d03159c0c3467f9caa26dc72b467d98f206f463d467b9bc60ddc6f246798c9e12f40aa86ca8cef28cc0488100814f081432c80a68ceb31e43738c7a8ce732846544671947219343658153072919be104835a8cdb28e432684df02a61b2a335c0f703150f5e6f183d71bc919a61de80fd07cd199e11b831a8ccb253c255466398f21b7c63d46619a6209dc69942b79c0a0adc703465f9a621fdc699465d99961d5466640a7814e1b2a31bc5510b02154c6fe8555052618da321c7470c85196e3fa86498c82267c254412d94721d2409641298a8e061a093cbf717ea049c09481888c8f12e40c346459466091408046438e9a294a31fcddb1bd918f606d80c50d9918e652282ad0bf5) (q (ReplayFast.packedGroup 6 0x236c0058c9d19650d061e38340870f0f1c1c3492b903236ca494c8db1935247646d8c98923720646da404f922e180201ac04f0069245652384e1153a129a489c593033e17620b6c16d095523860b688e08ddf290c327899f0c6d18b60e981d1091d095e3a4862c810b0214081413591b6206412e8d7f04ad04be1e383b90ddd03a651f8a410fea04bc0c3810b01d21712097c12f026a0f8a488ca430272050c418490799ae328428245098a12078228cc50507ab146412d43b187ee0f543fa84b283e30ec40f849038fea21da09dc13b02710f1e1e38a431d2a27e474b43c7878e28e247fccc508a923ee25582de91ef17443db878a85bf0bfc56382de91d71d3c0fe8a3891c31c6424384c7019e0ca2255c4ab0652136a46dcc8f03a63242392ca39196e330c39248d7948e0c14252846e91a7291c17e847091a3364c4288d94919f1fec0c348c7823a040a462c281030922f63b08e4c9177291c252834485cb0b941de48b99482267425948b79212220a45ac51b04191cfe1ac8a7906b505ce0b281730e7d22ce15985d29153097451a81c10f521f12450cccb03f6333244fc1fd193e33346548784847f28ec11f80cb0429226e11f8225015e087a30cc16702ea1cfa30bcbf717ea186430b8a5291330f442144893856617ec51e478384ba28cc5ef8715051109fe12e827f0f0509765d98bb504ba02cc51945a7995632fc41a41d383a6169c51d4095894a0252440c9050216139a43fc7e31b1521f651f89170a9e0ffa43dc6ff0e02061a25fca3f07fe2c0c25f427f84fe03b438a8be090f313d440e890d109121de51f8905077921d646b88eb093921ce22084288ebb08c43ae87268c6f058457e84bc8bf328e43df85f882230dc44618636808b28c4088804490d728ec3c9848e90131d94400c25b19aa33aa235c35115620d4a19ec90910110cd62358800805f0cd4017833c9013153c441426f86ce220a12dc65f04b507fe32f8525198a07fc66c852d19de14cc13783a10fc614e46c5851d1b4215bc6da88090aa5083632f820c90bf197c137452b8cbe14aa42dc65f03fd156632f855884af197c12b46378c6e06220dbc47f090606da42cc483035d215e51c87bf0cb2158426a40459462011407042fb85f6219c51f463394761a0c1b143cb903a0f2a016c35b005a0d4229acd731b1a20fc2978db50a6a372429c8ddb0a3a37b42b787d30c66154a41fcd8d0df920f6519805d0c8920ee2c987930f1519ce66c845508ce19ca302c31b076a181240bc50f102d1c863908a36907329142208426906320cc58388308ce328e43388ad70cd920de51c87b30f62061c32983948cbb197451b483599ae327c2824829948a20a4213483390ea21cc254483190ea21cc1f147379486132458384ce8b5b248c2d6468d9caa395c4d4873681a7364c6ca80d30d1916b62d68187103a23e2171c2e3147d1d560578a3285c71d54171482d8a1e1f9a279ca3f115213ca415ca4508820f3a414c44114690fae6c983eb1b29209e16c8a30904b291c23b8a3707ee12141b944dd947227b43a684dc8cbf33e41188cf681eb197c07a882318dd03d607a8c86904731e463d8a9918cd20666d58da905f6219c51f47379caa1cdc72b48178b3a174a405c4a9160e0f8a30ac7b30f7e202c51d460f8c1e18540c547a78f4e0eea40ac35f0979204e2b686c690230e041c7838514a1203e40e81e08e0712bc46d849683cb02ac0f244d19482134457c84b48b57024c10488a307660d422d3c703146d06ee2d385ab030d06de0dd81b714a120362a284a09017032c51948099b9239746ed8e4d1bda1f4c3b0480798aa115c51a8c83190a19f46338290876b28ec1da831a8ed3042c3b4480585f21e843b48a3e900727cc004432f865e28ea400c69503151fe64fc84c88fef1fa408584d28fdf0be407583588af31ed42c984a28a2337a46f584631ba215e202fc51100be28ca279c7f309e51f9e3df82048e4f28ec10b8a81043914a64ed81ac8a4b14a42928ccb199a330c65b8a9f196908ae008801704560a041d583508bc328cc5ef825d01d9155e6c988591b29155625285e0852b0a542ab4285852a155212dc25b0509197e07a8c888aaf1c9c2ab428d8e4e38fa145c28b0cbe0a346be47e5851635e23f1c28b1aed0a4e6ff82928f4f0d7c52245978166165c51945b3816616cc5194231946a28dc3d38231146116c605985b114651f3e03a87ce8f471fec3d146798cf2290a0eec1d303b91f5e48b87d6887b28ec3db843c87d301d41f446c9815a1b2234ec69d146d176e52387030dee176a1cec7010a8e0e720f2c00d03c9148643585208e6f108c39b426d85ee09b404542d985b228ea29fc6fb0a7e157425046ed8dda28e21fdc3fb07f10906040824088af111c22b47e185ee0d723efc9090b2a23da3cec37f07be1e7417f47dd848608fc26ac4d514711e5e51982450f2d1f6e3d985d10f151f6606a818a8faf153c2d247d589f621222d2c7f513ca220a05fc8f907a60c6c2d280bf14611f4e6fe82928f9f1f3c52047d18ca612e23e7c58f0c82134225cc63b09711f36521899d0ffa132a3e5c16903151e2651b878909551f261d78380819b03040638184816702cc0668a308a3b14742aa47c785de0bc452847c585121cac1df867d18cd1f0e4848a3e8e53242447b439f9bd2) (ReplayFast.packedGroup 6 0x372207ac0f51251217e678885e923b321448e44ad948627e42568a389223244452048fb91f628c2459c59f116524be3a08a3c8e771cec51d437786ee28ea228c4511475226e4978a30865f16cc197483183a2226a1d8c3d10761025604a8a46903320c452048178d0a205a2bcc57914651f3e03d87ce8b0b161451d46eb90ca1baa29ac93f0a691d762a18818809f013c51f451183a61d7216fc2df146108ee02f823a84a3050c12842538412094a100c511040108364e0820c8b7b213c42686428a1728e4383856b0f660cfa24ac50d0929078628581e0824f2fdc5fa85bd024d25f63f1850512f91e3e51889170c6e13d443d427984f2098a0e1c1c3146d1cbe397820c82371e643c7837e810b28cc08d808493af33844ac49b7947227dc3d989b6935b1ecc37b878a801327c4004473b8f661bdc13845a799aa0f5227ec9ad0b4d087651980770439096e27e825a8c6f1cec51844cd946615b452189f70d36128c363858f0c6e133432887fd033d27562cd859f030d274e242847693a314e46ed851d1bda1f4c4e7ce451486290471983db0c61271e37789c585c21f5a4e1c3bf0a05270664f872e8f3b1e7451849bf8a1e1b0a11fca3b03a208fa4ddca3913ee15b43df89b78cb21352403c807123924ae6cf892a8b0b164c3da8376834716140d143759ae60dd24d6c42119a91b5e07c8882867713a41ad86d706fa0cea44fc04f156e1f5a379c3bf000a227c0e0462f97ee04745fa42ed8dfa246c51e8dd10c5e0a6449588d105da26b43794413877e104c63d498b97ee2fd44c581268c5f3744317408d876602324dac7dd042926ce122821e873b159c1ce41219ad60f1a08fcbf5023e04824d5c5a3025a062a4b8c91b12e1268e523830508dd035e06b80a50d8926360ca80d288472634519442188ce32da209cc55134628d21d1ce551cae0e8c2118421082516f6002860e82030404519451b979228c462a8a3514662f7c38a825c880316f42004459948e074423741fd996e335441a89ab0ec907ee106851b199633343b281fd03f611624a8c28d1c990a761d5829d12a126c6110821e935b08344ae88550a35254e4ae84f88a6b1be44a9430b9792315418583bf000a14d24d5c675077d26a604d84c6819f033c26345e18bc209fc1e68bc8934f28ec05e826686eb361c4c74105820a28ca1b6cde31bca0db41ba8a50934b178413f86c91791268e1df825d09da31e24d0ccef10bd0dde37b8793098504461bb8110932b320c48e430b979228c462a8a35077e09743318416811b0c2c0464993810e0ddc1a9499188be31ea375c5470dd5263e6ce892a931b0934119498b832a183a2aec55d0821086e10d858e80670a441df402b805600cc3a04989809a012c42146eb8df61baa4c3c6fb041d02360468350930b1c1c0a34983821a220a4c0c14d08d925fe328899f0c821d2425d497d87aa0f1a4bdc51d0fa618c24adcda10a72246c28e8dc90ade376c4ad4977877e32aa42ac3bf0a09155e6c98d950aae2154529467b9bc6379433d811092e314dc14c496f9aea361a088c8c9022125b628288b492d336744958dc485db364c1768d9492c31bcc495495f814e19e24aecc7918f607040c983fc8a633744661867319de217c3f18cbf19aa14c46c58ceb1b42096c48d8d730a6e361c14c495b8ec6154a097c7611d0e04ba335c66b1485241e65a8787197e241a4accceb04b5255e1df8cab197d255614083508f972f245188a3317be1c54289412f9c9a397414b812e8243048452844ff89fe083233cc6790f9518c62b787610c62154a32fc4fb108914466e38dd70a22197c6f449538cae12e223ac47503092546182838d017a0e02080c0910201203e285880e929b15a41ce44518f6e114457984728ab3156409a857505d70bac6b549498a3e15d24a3c7e90e6925160b38163077923ae37c86fb030d1fee66588eb199900263dc80088d171fec34549439476032c2c642c7860a0b1a4a0ca3b10f621aa49dc7f507fd24d638389349267090c16c4805860a2012082c11302091fce18a832d12290cf652089e50fe624cc19e432f8b4216541978a32819f033c17f49398a9e070e4f281c2926f097c23749358ad62032027c54f009d24ce0ba84b28cdb19ec0c48de306e23792335c66d083605a433580de924f315412e46f39afe28f46ba8d870de523f64938008868f158c0c541478a8a0d1a09dc14702751b9e52087f311710b8e27982e28dbf14340c543fd8dbe1b9c0c5421d833e0fa42868ad5093d054e49188fc827b332c66a4137826e0ff40a9813c8073087451d4035807200d2498c5590ae924be2cf84f5098d236e2b3836e9153059c0b0421d844208d410e48198df60d1a1b9c7ed06e51f16053818a8ccf28ec11086668cbf0ea46dd4475857a022a1c3c475070d14d646d88a8878f20641e3853484bb236c12e87c483ff20641e381fe853320641e38298856f097446d82b68c5f0f1c3174553878e154a2bac8190ae9078e46d825d0cbe078a27ec25d11b613f229bc8190a6d0e8640c83a084d70974135455984ba236c2ac451384ba236c28944f984ba236c27c42839032236c12e865f0505112612e844889ff097446d84fe8e5f097446d872e8e57097446d872a8513097414440ed84ba03b21dfc8db077d113646d825d0899148e46d85228017)))) (q (q (ReplayFast.packedGroup 6 0x28dc1768137146a1cc451e835f120a060c227845b155e09bc1e9826f0fea24144f28a39148619643d986f70c8e1b2436b864f015e27943fa868f05f21f5c07184a68e631fd44828a3713ca28e4521865905da1ecc37b8647148a0d7c51a84c10b9a0c943fa890513ca28e452186590c8e28f452189e50fea1a3a33cca3302ea0cf41ce85bb030e206c03783d309ce28f448f8a0b0cf21df436b46799486196405385d713da19e236bc9e5079e184434783d10882220c32480d50a8e163c2e084a9127a1c742e8870284df0be4521834313ca24143fa881d10360cdc0c3854704de261a0c1c1830fda0f4a347c3cf0c220f4422086490b51193e0ed81d908e90c96521881d103616ec19242ed948a37d451b8c9f026e319c1764647947215343a586d707290bb651c8467196a31540f580f5195a330c66c800b0a4e338c4d0828b1cca290c1ed8e4518de28d451e8d7f155e1844719862914662f7c4dd80ed05222474654878712b21f946c5852f0dfa14dc1e784411ad635cc6c38e8705d918a651d82250d921c9c0ed81d908e9181651d82250d921c9c0ed81d908e916e64568628864b1ec4192433d8f661a142878204864b1ecc52186590ba2061c0bd80a7064905ee2e8864682eb2834492880282c32b5c1ca4137920a29141af8a3102f6168409b8a3713ca013c3eb889f0a9e1e4c4f384870c6e0bf427d81611272290c0ba8a430fae271c19e84eb0b7505d6252817502ce10442758093125d05d62ed84aa82c328c4482817b0b4228dc31b84fb0fae279c3c9854f13ca29141af8a390dee0cd426d816702ea290c32c8161099e16ec39884ea882316ec347818687c7290c2c784d1064b290c2c7865506490cce1e88441087612cc1f181510b5108fe2c785bb0979060e40e8183148504de518817b0b422414522841107a628dc02787d7113e153c3c989e7090e18dc27d823f147a04344f2837d06be290c1a1813709a62224302413785f2129410787411466024c3db85e309d604dc3278186847f24141e98a310b42279c44f804f148a28f451c87b30dee0df41af8a430fda0d0c32c82f90666061c2dd85b9047e19ba327c06f0315181627581868baf196405386cb0db6062a2dfcd8705d9156e1e88441082914fe2a588ad1105134e49e8946882328c40bd85a1120a29141af881d103628f45218a37009e1f5c44f83430c6e061c27d84eb01260cf420882f9130d104617c8a330e8226142eb433d94860b8444688910c9d08fe51c84ad047e1fe2192c6351152062a147c92913a108fe10480df01260d620fcca3109f607e41f841838a1616ec521881b1472142c1e587b30cb227dc2e8828e82f729140c1817b155e28f20bdca43146228dc3eb8a45082228d448287f502f6290c5188a370a9e1f5c4f28a45082228d451d89050fea08fc0658a390cb214fc51a8a43146228dc3eb8411120a1fd42cf859b0b7628dc2a789e51072109c34883d10f9e210c06a833d09660c94269453f947628c441c84270d220f4420a86490b52043408c853f05fe16ec4ff82310a2212cc2df85b882f728c451985950a9e279441c84270d220f4420a884b0c9216a40bd810d01f217a41bd87a5124a1e7425484b30e1a156c2dd4183948a060c5578a3c8307291451a8183146a20e20c1c183146d16fe4b58604882328d451d8a3106be28dc02787d7113e0bf451e8611056620e4521881d056628c421383d11402280a107c4a50e79060e518854f113e1f5c02789e5147624143fa835f084e1a441e884151486192450082f91406210c06a884b0b5205ec0b8810d01f21044518854f13ca28ec26988f311f20bfc0c185110f4a083c3ce85be882328cc2ca84e70b8623e40c187a50f3a12cc25485bb0e1a10422dfc5bb0965134e51d85b3065e166c2df8a390b7627fc19a86590966134c0e9896b1369280e52189e50fea206c4ff8a3d0b36261c51986eb07ea28e24c3c3b3066628e4252875e8667290c32c898701261d041ac84ad066528063fa89e50c9228c420a854f120a22b42d482e1103613ec0fc89ff0b360fc24ffc1870b7618ec1f149fd87ee11da4fdc25f044a087a4c0ca39094a07544c044e58dee095c27249f58a9e1e4c3c449f38a0613f2327c64f0e6d1fb65218a39136e27dc32c889d0e6d1cb62db85b5066e16ec3f687348cd71bdc12b872c862b0c5418f8356851f029c335427b84f60a3a4f7ca3b0dee1ecc24b44cd8ffa1cda0feca331246133209ec1fd027927a61ca8ad702ad1b763c389588c1f2fdc3078bf48db71b6c36e8a5293cf28c448b84f50c6d24e651b86ff0f2624e24f1c0ed04fe2f845e589dd8f2610f24d9c2251365038e24180e293b703b414849919b4224a2385ca3b0e1525b65fb812b17e924d651b86ff0385246e37b883a91c328dc64f846712d921de6b586f2906b0be407583568667082439b40e394620cb4199847f0226038a3fbcddd1bd9071663c81c518f51bce225892b1afe147a260c90510ee2b4426041fd996e28e40fe86f3106916662cc89348f47264463c42559caa095472b43fd98f20ff463d41e5947e1c4c4704013802600540f2452b903601c43fb406f80da01bc3d140418022003c020428b8a560a2a42dc85b051514b6295852c8683216c296428786820a1a13dc34104f514de48d85369383246c6e549299236) (q (ReplayFast.packedGroup 6 0x291c43380631486273451c86591cca1844520853513ca1fd4085818d1afe00b451d86111482090c045846904be209a016c2050b7e143c1d58a3317c2032c2c1866700ae12b40ca8ce3147228dc2338cb518aa07ac07a8c9f195a330c66c89a11ad61f8c6338c6f01da0a4448e8ca90f0e25646b9883f0016149c1458d8d0a5e14dc7198dd1005a319c62a80ed052228d4314830a854b02bc349406380c62912149c1910215018e3988ce318aa07ac6338c6f196a28e407a800b146a28dc64f8467195a149c6618cd913420a2c74380630f7e1a845f08c7b01da26541488ca9077e1e1c39689591aea1f9441f8d8d0a5e14dc1498441079e28f2149ce6510ba37445818243146e35ac37989c11bb615442c08a3d0c2229047198285139e1f4c6fa86150bfa0c6c51882310a9e1d22100c89b0215018e743873110ce28d442e886310ca2c0c2d582a51cca374451c8a3708ce32d462a81eb01ea327c6568cc319b2002c2938ce313420a2c52189cd18ce31bc51a8d6b0fc6018c6718a39146e119c65a8c5503d603d464f8cad198633644d08d6b0fc639940058527051628ec52189cd0cb2319c6378a35075a032c3338a3d08b6184415687c9148227943fa8057095a35fc0ca8d8b0a5e08043088a41055a09fc2348bca84030a4448e8ca90f0e25646b986fd1b0e14dc100864907a20f3a100ce331ad637441f5898f1382376c2a88581050a273c14982010aea147c39683bf18f231ec33a845f07ae021c6f483150afd018e5198bdf0b4603b4148891d19521e1c4ac8d73107e36342978537147a116c227861107560ab45208e3313ca1fd403184ad1afe00b451a861114820ab4521841308d22f2a031ce331482338c51c8a3708ce32d462a81eb01ea327c6568cc319b226843f18c6718de2f7c0768291123a32a43c389591ae620fc0058527051636342978537148628cc2d18dd11476196451a80df025a1cdc04983eb04120d641a880631afe361c4c789c11bb615442c08285139e0a4c10085750a3e1cb41df830b038a02f440845ab8e622194431885d146a16fc4158a3c832b28e43a5854d072a024c07c831507fd00b639686f30a3e27046ed85510b020a144e78293040215d46c983eb0596065401640578c22290406f8737012608242d5835900c6015c1f683ce8e93226c0e1810a8b7f37d47328e87147228dc2338cb518aa07ac07a8c9f195a330c66c800b0a4e338c4d0828b1486319c6378a351ad628f43088aaf148238cc4f287f50b7e0a4413f8469179516fe52183db147228dc2338cb5198633644d087e3193e391448e8ca90f0e25646b9883f1b1a14bc29b8d7f0b7d051607b8144859f35cc6c58d87059d064e069819307d50b3e41f8970805b364c06982cf00591cf66548786893f182424f46e585c21b9416d4731948a19e45234145897a05a40a2818a8e5b32d44708a38854b0a9441c4703854a20a236bc56107290a1e5198bdf0825098614382608dab1fa42be46d184be134a366ca3b0f2616844f7469593c628ea347c54f146119e651a80d7148210ec51e83ce8c9f074c23740e381c628da326ca390f661bdc0c14647916a1bca302c567093916ce27a85ba823f047c5fb442187aa108412d45478cd216a41de421d80ea087206bca4501ae117451e45299bd20a4a269c0af136511a6213869107a2156c4ff41379372266425940dd84020a4a06bca3d148a04dc06b80dd155e11a417e83ab0d9a02ec212858a88d3291451b8a43146a279448287f50982173430085f708d10b9e2758410816302c43e442b58f6e26fa06eca3d0c8e291451b8a4301ae28d43268647148a04dc06b8a37146a1fd448289e50b72290c30883cf07a2110415a83430c0a1fcc519883101ba1a3c1e4889509d503761a1860514661fd44f28649120a16e43eb85a50102151c1e484d307a61cb406a8989109623cc2e8818b0b1e0374505884f0da208c438c870f0e061eb429482e6856b1fd44f28649120a28ec11281d110620ed416c8a330b66090c49188f9103a206c4ff85470ad20ad4441464d884a0be425289e5120a1fd430883cf07a2110432683430c9e279448287f50a9a151c1e480d50bce16ec0c6858a8c9f220c1b3875f0e8228cc04985af0f6e13ac1e4868f07a6210c08686d5093e082404b84108c9b0be41fa8a3a8a5327ac2944647946a291451b89e5148624143fa84c10b9a18042fb846993ca24143fa868f08d218ec1e44605920a253449183c907a511a61e7861107a22062192c7e51b150bb66f58292856b1b1c170426f931a0faa03cc1d700f1038e2a787930d29035e09b89050fea29141af8a35147228dc4f280e301ae1ecc37b8a430cb20d0c323826f0fea24144f28a390dee1ecc52186590c8e28f41d680b1060a28e4521835f155e1f2436684690b9a0c94347426f94660e7419e85bb030e206c0378a3d155e0fcc30883cf0f9e0f443ec422f845e21620c1ca390c9a1d244f440d781c628dc4f28a39026e24143fa8a45146a28ec2fe8243134e074c52186590c8e035c51d89a703b6076415a86051479035e51e8a330dd6290c0ed81d9056a28d44f289050fea0d7c30881c909821a3c5198a430cb2207440d88ef11b216ec0c383e30a1a035c24c40e3947228dc4f289050fea29141af8a351486196417687b30dee0d0c3238679148a) (ReplayFast.packedGroup 6 0x16bc51985a11462291c45684851c6618345f080ed100e32bc5e58117124e32ac662845500161494378828b0eee16ec51b883114721f444838c9f0a320cdc3f280410cb2120c17c82250b62097c10f846f049208dc256806301be0d7c049842d147a10d41d986a104121fba020ce87106228e432c82f907b60ea4474810b02be37d46de812107b613bc0208d6b0239048612f8e8708de1e641af8e6505e60482456ca470b5e16845198a31109222a42cc8a3c91530be412f84a69093000419b8a4310920d0c51b4849948209b451e4519947232d4233851885830b044e244b9948e097c238447d87ee13821dbc3b708f90cbe1978a42891b2be4424432f8b62291c25c81d1091a0cbc518471f946e152438f46238b761a4452044b98972291c2d785a1146628c426981d903b628f422e8489086112e651c8a470eee1dec21d8a41147a16bc2da85b70b4228cc2dd8a310b32196451b86d10972188a441c905014119561258a348aa737146ee85510a3a15bc32a855282070ab4441402994661294048824d008e040c0148188912324e40854799895a1cda356ca4505621ab2258c91713be26f43cc84b0911b1ef451a488385fa02c20b6ca3f1462168448487930a9e05b424341b3849a01740d9447388e6212a347c4930d1d21f60ea81d709111fe612e8a348c1f020c03d81170c1e28ca2eac1870a1e175238dc2310f26085a306c0f503d6315211cca31009a08e21c6c38d0ff10b6e16d8a3e87c70f8c52041e58e360792210c421146d021630680848e5727fc520425b84b61136395844c80ef01d403b4145920a05122bfc08f0afd13962728a3690e7291c17e846e89b724f426d422b845629121e3c2ad078d21864ee8a3a8f7b21cc522424b853e092a117c39b045d05d63de8174826f04dc52046498c922902004c9cb00111e463da891a8e93240c51f4397948e0e5c23743018f2228e2138c271147501f6180807c821f01fc08741619472058426f408b8612022a157c749147d016e157805a8b330ac4364453d90c21662295c861129901b6036852a8573150c15c44c1803a00640e0401f8046007c0e043e5861e1cfa0d2c4c1147d00961f2802503490b7629e82dc82db033c0b648438bce20fe2568408907329141dd86591029209e4938a348f971b1c0c5470d947a0acc22e83ba8507155c141403d8e1e1c3416f4025804a00f2262c6b7031511ce563884684e311cc579827085ff1e4c26282ff09f615242c7426384c6061203ec07d00f11166523830508b11cd651c86430dee144232ace5d1c9a1d843e98351875237b2008c01700220af425283508b7b0f4421345ad87ee2452035ca3b0b2621aa034c06d00d201ac2d644db8fd61cd2264c6111469131e518890d0d6d0aee24482ba898728ec3c687ab09850b961728a3a86c728e43da84d485cb17441b142db85b60b9224cc35f0caa13220d0c4a5034104ae0958113093107ce3e5884d03e50cd651b84db0b7a0cd2018c231044a131a014c03100520d5a339cca90e4a33143394803803e0064043830f06ad13f6518854f12120bfa087c365010e043c054444d84fe111c63789951956113427e8a3689430a5c25040b1871602c229fc9170a7d182651986090af11fe648c838b0a8d1fce21a8428825318ec09447ed856621223ecca310a96260c17f40f381e6144203bc07709f6244a210c4f908411bc62df885e8abf32dc39744a187720e1c13d42dd8abe128216bca3d05ae2abc16e45cd947e21942e6439187221bc20e0c1c1146911b651c814908d91f2e321884f03e5054e42e81528f930e8429c42bb8d9206120fbc2bb03ed1ec616281148f4b01bc0c3479d90ba248c30a474990ba27644558902878f0acc48283d2823b39941e340859466021408e45b990ba16e2015c02b03111cee1e485a88e6328cc02e824d0201045608a819c8e5b399414b46a18b6e16d4208468f8936294210dc9991336086a0f8c49b03e119ae4f289fe8c530cc418b84a68c2b24141e488f88c0f32a43c2895884971104125410194660ecc080422b88ba0eea061ca3300ba129421180910456030a2fec3ab070116fe64f8ca913e628da2d5c9f5146d167666a885e8b23174439d457f80ea19043354575946213ec30384c48a2728c42ce89e6823b04740c445118b2228e2234ca43127e195c25e42019462245c100435f86be2912016c02d148a117451e4413960221f21d6cda10a6d0c563e581cf916a119c51b4195946e144c23388b4813b2c0c4d4810a805b00b451c809d0dee28da059c3d1088202863fa8842813b28d401681d30e6228e4581809d04861efc10a82d9146628dc0598a31032a1be427a810a813b1cc458180a1005a290c4e68a39146a081404e810b0df228da099c611147902762878097013a073c51940a1805a1cc451a8315146a291458181330216028422083cf1479028604d80a10fea210c1e883cf14790c5652086111479073e51b81959476074c3938511044a073c518402d948a00b451e829f107228d2016c731148627340168a3714721ecc521886510c617441028b03146a28f43088a4106861fd408583c9012e210c1e883ce805b28d4016882b1479051611882250d1e226a031ca3914861964053805781be051426f402d948a1cc47438b0310ca218c42e8a3d155e116c51a8a3b146e))) (q (ReplayFast.packedGroup 6 0xc3413480bf0b8a1d244388a3e86d32904256896b12f20e5c1b484b2892b10542dd44558a9e1762205ca0b09610ec625689aa85c70b8c52242fb833e0482171c45d053e1ef2094c2fb05f204a20a7c093011215e451c41298fbe28fa04cca3d05c635ac52283cf07a23994306800b020e37443b28e33148208442d88a471d0e11dc1fb812907520e5c13482f9146e327c2568a39196a176c2338cad14861ecc32c8cc301ee149c19f812d083633643d389cb13920fac3a3874d1afe14b415982ad0a6637d4344880719521e1c42f87e31b16368429b85390a3a273c3e98ded1bb624a46de87f5078e102c04c886f0c36212c3b38a0b066904a61e7821108ee0fdc52382e3148a0f443b28a41041616c41018a3f148604a45218a41147e1fd423b83f707a2219c186846f147212b43d986590e6e22a44e582b3055a02643bc8a0b119a219420d80f70c36212c2c781f3029d04a61e387a7067e0c1448285c50e9202fc40c881d103604a451b433f87ea11bc51c86590f310b8e4158a3485bf327c2df852084a30e5c51f4241947e28dc518889102d9086e519858f043612520a7c3b1095224fc2dd814f04a210542d4864b07fe14541204269948e0fd455a839683db12b40df81ed0dd9088e1408268828f21940a3421d858e291a083c21d146202f405781070eca08442d88a41148628dc51983430446291c51c84a5072d088e51f85cd0f39087652381071472088c3b28211043a031c17184a5072d087652381071472084410e84a5072d08763b28a41044616c451987b7043a084416f42e3867e0b8c51a433f947e242442e8a410fea28f42da82bf13fa06442e285470a8a0f22171c82b14790b7e51f8a33124621742b1818b13fa13ca0b9ca430ffa18640b9821282431e4c16f4107947a048451f8107015e28c4484853d10ba088c3b28a41148a1ecc1e783d105c608444fe42e385c60cfc30d889307921fd427d88410ca61a0c31e433f888228d2083c121147e217437782230b6228cc3da856d12461b1c1708a4313ee22943fe81070cb21d12179c7eb08e508ce0f987f108e5048647786ef148604842fc8a3282431d945208a43067e084447781210dde088c2d880af019628c432c8a3d0f66290c5228b07127e24f406f80f70ad616ec265890d046629141e783d1160a227439b835f05e60eec20a82b308aa1182265ca4306be117426787fd0ba21f12119c3cf07a20bcc1dd8415056608cc22ac4f50fe21df4422818b018a22ca19fca4311de084409086ef067e11543d986590996227406f445588aa28cc05780cb148608443b2820b0b62080c26b835f1462290417983bb0b6e0acc48688d9017e1d9c43684a7146e1c7c1fb80d90bcd135e1088121067e290c32c84bc88ab290c47786ef0bf10cfe52188ef0422048437782230eca29042d8899d09ae1d9452088ef042204843778223041616c410180af01960cfc51e882b14690cfe5228a31121a290c4ce87b3067e196451e85650b6a062c27d89030a160cfc3ff889d12ce225c2e880bf0e1a1152481c7370f4e0acc46c88450ece17c226bca330f6a15b426b8107946615b43da810690732914156883891df084452384a5072d1f2e3c9871e8947062c12b85650e89041e2518923020e1f2a3fdc90314891bbe37b8a368447088c3268a3684470844105820311de28c405e80af04460eec5198a4712460acc3fd8a3f094a0e5a111ca3d11de28c40578a33017a248c3b28a410422082c2d88203148a0f3c55783d114861bbc3db899f127e244c40e877f09021df4111814b120e1fd44fe84a8922728cc52389230ff628fc2528396920f291c51f84a5072d09e62dd84d084cb099413c46ef87760d7c37748ef91de084452384a5072d23be3b28a4111de28da481c7651482032c156863914660eec1af8a43067a16ea477ca3f13ca013c3fa84128ce3061c1e4867091c31fc40c544b789662b8c25b48d991ea2c144794233921a08ca310c3d10bcd187630e8a328ad315a4310419d858a0672463c8a1024d23063f4887a85bf152416f40539466014c4634765947a1d92456c9d3148d1fee482885d017d1d963088a348a43217c4be43d58a86148212dc7f9193e141413f88070b7e28dc1ea825b0ff61d9400281c091530d7c1dd477b853e20a23abcc7b18f2332c66687fb0eae117a201c8b50ff61dea119c3c911e905be3db82430f6608cc51c40f789be03dc06f415582aa21040b7840290931f3c0cf477b88ce1d9451c8003114206223bbc363126613523b6ca45091217ea39eca4509120eea251ca330ada248c3da85af09451bc60e88229946e327c39e41af845206ba0d6c9e50e9a23044d781ac8ccb12cc1e884288637090c3d9831a8b6f0f441af842c878b28e425683c509a916d61e883ce824312b41cb40138026290a08ec94b0cc9010651b8c9f0a31004e523811d00820cbc3bb876d0ef616bc2da85b7146620c419f80930242004c3088a3c8027290451e8455002607640ed84890f4d004e00987a7056612240c883370ce31dfc26d44ef84ae28da22aca39067e15944fb86590ce2029c0c5858f0ffa265a090c5bb1482184451e411d8b4228c2020ca470b5e28cc2d08a310082290424288491152166451e40418b5e16845198a310082166451e40418ef61db41978dd11486391442485b50b6e) (q (ReplayFast.packedGroup 6 0x28c40e88a45057600442448ce112b2082c54e8a430766022c184828106ba014407f8c6700ba117416a40ff9246201c0c88c55146a0d5414889f70ada0efc260801f0cc619d44ae830f07861ff451f885d114901de51e8a37001a2f2c13f8807193e32a40df83e30652290c51a8a39076629143b68611079e1cf463383d1086a10fc1af845b067a12d2013c3e30d5a120400a82de801b10e451a81d300ee10e43df8a3503a6003400a818f004e076c16f8a3714762184403806b030a28f203bc0ff03b20f8c51b8a3b10c2201c0358a3d079e18441e88a41040a29143bd890d1416283451b87930f7e06141f4875d0a86237c03b420585f21e84027418584fe1a0c51b8793148a0f3c308877b141a282c1e88a4107d224341e4823300ed03fe51b84b1087231540f58a3501fe28f40e984b708721efc52184b10bf2196451a83b3148a184439e83cf09022abc22d835f089e0f4421f8c67040a0cf425a85ed134a037c1e28185057a11d42718001050220fc13b835b0642057a07fca3b0652201c13f85e11792319c11280af18de265410c80ff049228f463d81d3148617e43df85a318f2117c0e581c504fe2f24522836b810e166415d82bd05020d641b5843f079d13560c282bd12a912de51e8a3508721efc522868503a6290c25885f90e7a0f3c3088aaf08b612041d9844f07a210fc5208c67096a26940c282bd08ea000414085d10ace17341e284e1064213a225aca411486074c3df85a30bf2315451a8807052206441df8c7918f607141fe845f06d2021c2dd85cd0ace0f1441a44b18872290c32c8c55146a074c0e88a37147621843c98685148a12c451b81d303a2218451d8a35100e09fc25a8bc88963064425b8a3703a607444308a3b04fe2f242588a3c896f00cc51e887d0c2212042de8a4118ce1c7c14883bf07fa0da42dd875d0a86071c399873704121ff43d081a0887328d40e98a3903a2075c0ea8a37147612dc51c81d1147628dc0ea81d7146a074c4308a45147a21f439e845d18ce0d544d28439030912de0c8880704fe1a545e48a45096b28f4258c43905751206522845d0e7910e6000801107aa1742008c3b301220a040084355946e315451a880705220d543ab83be863309fc148423397922f2c2a185c90632174203bc27f17961c7c0768be100ee071c119818a881f07cc0e3440d8f26153c4f2857e87d31a5c2d6883f02ad0a9e5228441084d0a8e15182a705bd0f8e007801705bd0dde2d0837687bf247c32143cb8e4607fa019c6bb0d4a319c63d803287831f8c2998d8b0742256a1deca3f0216013a06bc10b01ad0da652087f1133a080a0dec1bd0d9d0d5651c8cb703a2327c6708606827b04f44ac408d8412023451e433b87be0bfa194ca3b19c61bc44ac42df84be275c2c48228857f31bc4ca4259946606ec302818684a7268442f86f119c1082e0f481df196e332c3c24203896e29020dfc1db03ae1e1c4eb4191946e327c2df89590a320744670417b83a21c2a0b2c35b06aa0594274833b146505961be85cf1471058e4058a408297291c2c482c6825328fc42e83bc81fb1efc2b684d481d3330c66c40b994661efc12c40b5946228fc357867880c729145238765148208442d88a4300c602f4065821d060a28c45198a3908de1edc32c869b095a0fa4376858f01321fec51e4099948620e451e4063842202643b285b1147a0f3c1e88063056617ec07480b9015e28cc3db8a4305661e9c0ae847707ee290457f8369016a0c3413482bf09021d242e28945147e24443be881901fa06fc36586c302961b7a074c689088e03d40058a3d00c60acc4038caf0a4a0eec227845b14861e9c04c815d0422041c23b83cf00ce0f447328df50eca29041ed8e4507ee374471985b1179203a415985fb14620574521847707ee291c520881d15fe0da405a83f5061a09a409487490b8a28fc3b3854b0a8a15d41e485bb07c503a65198be101d228f44158a3481d335ac40e8163018203a4120416388ee3a1c5238a3f1b7a0ea4134847f147232d451b8c9f023e119c3398827017d057e52085cd0e5503061348629005902fe29682de816b20743db8a4314720f2c32c80f70dda17442dd895e80c728f41e783d114860844083847707ee02643b28a41041616c410180bf04221d945208099041616c410180af016a030423b8a3d148212c4521865914661edc1e783d107ee018c38386ed0ace25e44b5837b0d8e0e5425984b502c60ca2031ca430cb228cc3db83cf07a20fdc520836900c624f40af815b11e212cc3bc8a0b141a03dc10d4063879e0f4452183f70ba2018c1af89750e7a06440c38a370a12215c31040638ba228d452186590f6e290403181870baa142419e850f009a1b3c0de81a70286103c51b86f7135503062588a38817f28c426b8a390f6619640b28253031e030434d83e90b1e243440b80bf11ea16ec0af877902f612cc0c386350819094e51884d7079e0f4423b83f7148628e432c87b314820da448688170dda02fc47a815f0efa061c0c8806306be1cf20b2c4d7147219643d98a3d079e0f4423b83f709e60da448680bf11ea057c3bc80df01ee03bc1e085770872094c0b1816508e513ce51e877a80c7290c0c8893f0e0a1db403144d7861a09a43e180be899709a438f8a3887cb1eac3c542f585ea0f92258c47707ee) (ReplayFast.packedGroup 6 0xdae13f844681db03b422b435792be290a17fc2ff146102fe39f80be83cb1c640f2416d82da28da0ddc1bb0ba90d562268420850f0a1c51f41c9855a072208dc11b14890b1e1638a46811b1ffc046417b86ee28ea0a7c17b1475021e043814e82430484518433f84920eda194c9e10eb50c2e25283c4854b0a9451d41bf837e28c20aec07502b90c261ea867085ef206c43484da80cf149403342d5844a0ed2167c9a110b5019e033885a857b03b422340e9947232d423380e8857328cc5f0811704d5088e17b8222856f245c27a8030839f13e40e742a7921a168446c42a381460b42149c6111469073e0e7855e84e728fc1b08272852328cc02e8422851f28ec2e88860850f279449d425d895e2b7424b4259926e291a127c8b50e5e197446342339466143c3db861c84531bdc3c683e481fb03f451c421194721bdc3da85a28297291c18284e0802f1e84523400f802e003c0a5420b925635fc28f40ff849e03fa102c3b309a907c602085fc8397196452141bf8c160fc20cbca410c76171a0c0c3af01960bf41c0415d811e1c820adcde3117e37920aacd7f147a00cc29982eb0fc5041e3db8a0d13e2041a08dc44f0fe5041e4e588fc81bf28fc33c827707cd036e40e881680ef28f414080768183097c13340bf86b213a404984ad01bd01de15582d480cf19cc4d04063846e26c202bc07309f6055442080c50d890106020882b1469010606d86891bea391452187651c6629040838dd104220f3c02b8a3317c202bc0318a43079e0f44020821100ce030451b83bb05660602033c04114861d941e783d1042205ac51b4063979211dc0338e65148a35ac7438a47088e03d400583db147e36f41d4839704d211fc24d8a37193e28e465a8a35195a119c661843518aa201c2928cd9023e097405f405794861d9452083cf148a0f44020890d042211dc1fb8063124a247c02b82b30556205c03b804100ae0acc40b8a430eca29041e78a4507a2084423b8a470b76063c244811b0fea253c51f82f9146e176c3c982b882371d9452085bb160e084423b83f709ee04e40ad8a3f072e09a40f68a3880ef01dc3db87f50fd628fc1cb8269146e28e41a18681078901de06a84b30b1e046c2658a3f0cd20a4c03b415b830228da02bc765079e0f4402082110bf61e9c51b87b7121a291c5218a41068605ac1cb826905f212b41e28a39067e176c2b38659067a16ec0c383c900ae056c06a40db94861d94520821100c6032c51987b70c7229141e782ad07a21e9c51b8343148e08741828a3908de0cfc2ed8659067a12b41e286ed0bd61fec0c386c500ae056c0ae877b01a2036c423419187ee11da0c0c2110eca05ac4868793148227f43fa841502c6192431d810b0fae132c2d4416b948228fc02789fd0fea218c20a815e808328dc0208a3f146a084423b83f714861d94520834302d60c341e7882b07a217341e4817f8fea2414324854682d728c40578a330f6e290c51c86f70b46010451f86eb0eca29041a18a35042211dc1fb80630b620f3c41583d107921fd448281630c92151c2d488d510c60ffc38e88f680832f2c13f844701ea002c4038caf0a4a315451a8211020e3a1c5238063146202f40578a331afe2f7c6fa87651482290c1ed8e451c6637441cb826905f212b451b8c9f045228e42ed867310be1ed42d1828b025a0f142ef8bf704ba01043f280331cca20ac6b583eb059d04464138504819b36f46bf87e50066362c1d086fd1c66033207fc46503e1033651f8dbd07520a3a03bc0cd14661d9452087f509661b9c03185b107de28c403b891f124a046a03bca311482245c3fa85c30aea13c40c5403f80221622019c52f1afe362a006ca37001a291200ac64301fe294a006c00d17be03b4403819114660ca43db851b07c6315451a8015001a2f7c0768807004e28f200acc6706aa0a4414383bf179631e463d85930dd200541fe803f02fe1a0c019869f022228f43be81db03a21a0c3428a330f6e074c24484c90b7a24345208a4306d2188c49e856704b201dc0ba8395078a11f448f875b0c8504461948a330f6e31ec2c98015022228f43088a41079e0f440e9886b18f21ba401f879314162834486816b10ea159c1e4416b98f20ff40cb819902d61fc434c85c9081d05fe63d8c790dd200fc51983e303a621840ed8a3d0e7a290c1af87e6807f0ca451987b707c6074c02f850f0d461aa451e883b10c2076c1088489007e0b7c0008a0b02fe159c0c386111482290c49f87d082ff074451981d3072a037c0bf81810c12282c1ef40159466074c3a586b50ac21a8c354886103a20e52006c00d17c203b44038015004e28f2088ca4505460a9a045cc9f0ce501de3d082f9009d00560068be101da201c0c88c55146a319c1aa8291077e0c2c63c8c7b0982007c3318675038a045c15b8a3d06521ecc5228a370dd21b8c521865907c6074c2cc82df002a000415583bb11521a4422d8a41037e282c50681850766022c15e828104ee01dc51f854f13ca12fc088847b06b2021c22f41bf8f6629142d087930396290c0e9878b0c5a174438f850b08be0ecc1b54185948627dc26684a280ef0c3c1d9807681ff27b420d40778cb2083c03b809306ae01441ac40778a220f143a5880308bd01461048798801b28f403b800d179609fc40383e3146a28dc64f8ca9037e))))) (q (q (q (ReplayFast.packedGroup 6 0x12b424d849309063994216812d193e10d41f58ca912da14cc2988cbf074233842ce835109a60ec2138ca3317c2045c269850504e10ec62d38bdf075d0a461488a3486b70fdc0b186970bde2382148c67d028e290c51e8a3908ce32d46fa8a3f17960dac518824b137628cc5f082b9022e134c4ca83bf01d2141417c8270830728e435f86bd0d82060c0c242719b7a0dac67082cf02aa0e846bf8d6b10fe3a1c51c8467147e290c1ed8e4508e238cc64f8ca90dba35cc11e88b51cca151211eccb5075e3152115ca3904221bdc3da83b0831f28f415683ab0bfa003c03b80b6828f28f4156822a81630ab405840a586420d6a003c5a11486001c11e8211031e245c0528a39147a28d437b8611148210342c7809f05c6051c1e485b5092908f651e8a330766001c51c86f7031e245c0528a430d7e1e4c51a861105c62904206823d04e213ac04986b904ba010441e42719482163c04f83c90b6a125211ec5231471065e08584ca813f290449f8196800f28f452285c704e228f43988007013e205a003c18f147a28d430886b3122e029452186bf047a290420589e50fea1e4c37f870110f60f2408585bb0d161da43eb87cf026e062c5068006847b291c51e8a3504e208f435f87930d72125a003c00708f508f611e82250082074410f4271947a29142e3818f122e121c2898a3d148a28d422e80a50a9e290c3c982710b86178c2ee84eb0c2229043fa89e50b1e16ec332819704020f1a138ca3d031e144c25d8917090e02942a786bf0f26017c519829104760ecc020841d08fa24b431386b904ba09c437f8701141a080428b86148977063c51a8a430c2215da0c7c18f148d12d63ae841082430e2c05b82ad0bf903ce51c86f70e9603cc090434b938612d20c7c18f147e0be42ed41ed819a2344404418f8b42291435f8a3d14861e4c303834b0baa290425d8b070a1a243451f82f9148608442ea8a410b6a1afc51a82e30a5e0acc2f082ab0d5a28e43c9825f04b206442568697135612543f8818f03da13dc09c84808a1b1ae424b44bb947a16d43038a3d0696290c10885d50a1a12ea2e7c18b1356173c3e744bb94860da451c8a410b1e179c12b818b15c6194435984ba8763179c1b483b109610d2e51e86bf0f260d2c02086b9092d0d2e51e8a3505c635ac5218a450c0e017c5198609148238cc65a8a3908ce2f8415e83b70a4e0ecc7328d7f147e0ea46de8c5501da0efc074852d0bbe17ac3f8899d11a214cc1d0834b0b6a28f21a5c41504063a1c2dd85c70e1a1dac6fa84731ba2214429c82d70a3a273c3e98ded1bb6264443f89a104a633841cb834b0c8917ae3038a3d00be28cc1d98a3914861afc3c982570a22024c32286b9092d177e51e82e3148224342f582b30bbd18263088a348c0f1afc3c986070d72125a2f5c5e115f217aa303ca3f05f20fd2302c20b1b8917fe63782f485f7020c17d43519b7a28fc2bf8ddb06a215444bd45ed8c8605822f5c0c50fa91256520890d0bc2062c3f8849506d11786062865e8bbf28f429745d99416283448685a1067501f603e82ba8bab184451a4553996e154a1e0c45107fe26841e045798af229122e7c4ad0961172642a81fa858324e407182c08b8f0ab429745c59b7a26422dfc98f07d116de52087f50cd515de48685a1148202943fa89e510ba1f5c17085b50c9109d64c7896111a215da017c275090a00ba2d8c32507e115fe6b984f28aa725dc2a9457988ba22322bbc417032913ce1f284f28adb04342d443758f26327c38f8ca907d61b741ba4455802e23e41828a46814b029405184548abf147443f856f1322157a2b5c6ad0b15158e0358bcb18aa09fa276c4210893319c5ef8a3117921c5422484ec8ac31c3c388857c87e3264437a83f08abf376c3b184a08aa732fc25a454b9142034a161c2750585118e2318dd11bad15166b5844b0de60fc42a941f584861ecc0fa453d892611fc271453781d23284339452f948a11741dd43df9ae60f7a22ac79308a9119602f84648a471f2c51b45218f660c2a1acc353156a0d6217dc2fb1461147e6ba844a8a37219c23745198f6a204a28ac3af10aa1ea43d14505822e09ac17a89a10b3a094c6708cbf09a6314c1bb44ed92ee31ec63c8a3317be13b425b40d381a628f2281c4d707cd13e613f8c548843319c21044f387e2135e6bf8d86899b0ebc45a44cb87921a2c0c34459948e129422c44bf83a222ea25bcc5506ed08fe11f8a4284ff09fc4ca891d10460c6225acc9f146e20041ea8467196e2152258c3f707f10bd64ca866101d900761d5801d04fa0bd2257c8550cc20eba23eca33049a17fa232c05d0d850a9e1e482a688af22ac36d86e4856b1a1415a4451877e1c9208cca3b0d0a114207dc0fb023212fa116c05d045911363fa89051095111e2cd880c887332fc2ce442386860ef2076c0ed132a247441189da88430af4637891d18aa276a207c40f147d104e1bb8c54881f1fd44f28413009d019e2918066859f0edc1df852501d20b3a1ffc3b7077e149439282ce84d70af413543f19b4624a21f4cda313810f9e6d1853680671f9401943e58fca36321f1c7e300650f7e3f18d8c87ab335c4ac43c58c1a32b21e1c60d195d002e306800a81eb03d465643bf81ea32ba1dbc0f500150ed63fc8502875f1fe428243778ff232aa13fc27f08ad) (q (ReplayFast.packedGroup 6 0x5946fa800519c205c451f8dbd034628f47328c5503d62f8407683bf146a3a1c17187311ad60b3c07489a107c60e8402f857f0dba327c65441a3946a184451e419f948e0be423c417182e20df451e4171947a31545f080ed000a33843988171033e1b7464f8ca8833f39945208e3319c231540f583b717c203b41df85251ad60d04002873101d226841f18a3308ce05946fa81171d0e35cc1f2850304ea14744e787d303ee21dc45a8c9f047a2f2c2068d7f06e905c651a861082cb29142e38a3c818709f40e0408594822794373858f0801001652180051479014e5188a3f0a9e2434520840b050e04342c7403d993e0d2a014c2010fad00165188e87148e291422e85a117920dac1db879319c228d462a867d04fe0efc292800505c6001c3088d6b148217641a0834308160be40148a3908a212944d080c507c600f43db80db0b9609bc0298a351462291c00287930c2229042ec80291472102c17c80110ad5014e3c185531ae60f942818053146216843c9854f0402227c3a081650126082417340539b7a2644732805f1bea0ab41dd403d948e0b8c308840b05f228e464f84a514820f6c6b58e651d0e2f241b58a311ba228cc061805d0766093410780911bea11f40dc8361036605241e58085000613f40f6402994621e4c51a800505c629143088a410bb2102c1d4834307b638cc6b585a1000e39945e4836b18aa09fc1df8e8708ba0edc6708dd108ce1b343d986a712fe00f45238a310f26184420582f9005200442b54029948a184452086a712fe1ecc518879305c6102c1a18bc906d60edc1df85251ad60d047328e8708ba168407480f313420fac1f180291b7a0e841dd82ad1bea017c4c88d7f10fd00f65198bdf0d6a1c541f58029096e36f472283bb055a37d46bf81fe805328c4486854f0402033c3eb818b02e21c342da844c800b28c452385a110d61bdc51c84a50e021bfc0e98793079220141fc83f700a628c42d0886b03a6291c37b8a39094a1bfc38083c9100a0fe41fb890d146a1e4c1a280c5148200f4014831301b6131c2e585d10b76163c3f584d10c421f3c387819f0622001428081a2807b29043808a31007a0bfc0df85b309a1014e51f854f0f1e080436a4029947228cc01483b3049a0244029440b948228c451f804f0a9e027c1004029947228cc02e83b30051030e519898101850bee48f890111e901ee518859300f60bea0fbcdd103ed0dbe25281d703d21352014ca33094a00a423681d3091d0bd6039801b07d609bc4d5836f06ca0ae6256875883ef16040fb8dda84eb37442a085391bb60ea46dd857e84730a2425741f789ae0fa20c1c01b00e6155c4f689aa82bb2fdc3128bf4828f32d451c8961131e09d40ca807b0815031604483650e8102c610883ea814732fc1bb823912ed01de666815d19950086011802101a501ce039807507d5006e041808f07d5006600c801b01a5009e5238027028e28f40ea81d70901017e7198dd107522742013c027028e074c52185f900ee291451e845d028e017c1dd8a4508ba028c6b58bcb06d60edc65a8a3908ce149c15582b104be33841a08c9f01ea03a44d082ad1bea3a1c6e88e65146a003430880cc8147291414f81f7085101de0138a43148a28e437580c4804f28c401387311479009e51a8027148628e44fb86bd0d8226dc4518736804f10746b5814717c22f2c518836b05720bd41df80e904a601dc6de8a3d148a28cc013857f076e149414583e3074228fc3088e331cca374417c83a90a72376c0588ded1bea1f4c1428e87139d01de51e8a45028e11740e980a303062f2c1b58be114620ae417a83bf01d20edc292814704a60a2c20e8d6b07c628f4522800d1ae60f942818a391d0e315422e80a30c2228cc2cc8467196a045c732805f0766171c6fa847b089601dc12f8ce1193e1332225cd6b10ee112c1f4447b9ba2376c2a88a431c6628e428e89cf0fa637b4359897f07ad107651e82e3146910663958a428653242c194440b8f5209ba045c3bf0116094a1e5c2f9061e1d021e0c74b0dad0ec63e98e870c610df6522829f0af1035e19880d686a314645194239803e049a0c7c3a91cca3a1c1e54147828e2912051c7f5120a028a0a3c239028e290c5188a3d031e28c451e8239028e0d44398418f86fa0be42528a3d031e025427583270eb10df611d8a350c2108ee3fa89e50b6a192411d435190ba117449183c707750a4618c8976847724143fa830d0caa1c342da8546831f28f439884a508ba241402f82f9012a0d0c2878327065a042c0c383c90822063c1e9837d0cdd08e60a387f5148628f422e8a35120a028c148814714860be42388a3d147216d413880970472141c20c823b0dd616ec11542918b9a03163fa8a3d08ba28d448280a313ca16d41388097047216ec28384190476084430885e681470314051829105c62102148c2e30fda2262138c6550e1a16d44414147828e28fc252839683db0edc07a8525068232dc6bf8e33147e0ea46de8e450ce632a41e089a1197e07b20a3c14708ba28f20a3ca3517960dac62a827f077e03a451f82f9147a28e42338cb5028e37d4518824b04e20a4462a8a390dee051c6fa8a4307b6391410887b517960dac1db8a3908ce32d4293827f077e03a451e824b1ad614b451f82f91ba235fc6de8a311d0e22b41cb84a71c66) (ReplayFast.packedGroup 6 0x10d44fd825f048e08d40c8812704b2017c249868f121e232c48283a7093a04ac51f809301d606743f7405f946a291400280e5079e10fc0208a4700a61ab429782ab13f6091c21a823504be18e46fa80ff0b6a3994506877d18aa016c5ef814914721ed437b8211004e001c386832f00fa096425684930f8e25b40b28e45032207ac1db8a3908ce32d42938d6b01da0efc074852d1d0e0f6c7198dd1193e32a465f859d07c605c451c8d6b0ba635fc43f83ad00be26446de86eb0fea186c2dd88b90b9d05c65e582390b4e35cc1f28503053235fc6c34165947e11340f9841a824f0be400b817f147d039651e805318aa07ac1db8a3908ce32d42938d6b00b62f7c07683bf01d214b47438a47146a01f4522800501ca24344828bcb147e36f40a682f90a7a072464f8df5195232fc2ce83e30742049c0028a4703b2076c2404127872e126c73283cf00be10d42bf896d0472169a072ca45000a03fc2da8a3500a6089462a81eb00b62f7c07683bf01d228e42338149196a35ac7438a470e1a0f6c03e8e331ba2049c0c880e5148a001407f807d146a1c3452381490422014c09385b518aa07ac1db8a3908ce32d42938d6b00b62f7c07683bf01d214b43da86f71d0e0f6c1978e331ba2053417c853d03920bd464f8df511e632a46bf8cbf0a66167443f83ad072e391424d8e65079e0a6402f84351b0e26444b68d731b7a169c375886304e20ebc2db84f51795039651f8dbb02d61fd430d8bcb1312058c3248e650c720f5c0a18e451bea35fc0d381b501c9049e0ec81db090103362c7820280a731540f583b71472119c65a85271ad6016c5ef80ed077e03a429681490f6a1bdc1088a45000a03fc52380071d0e28d4386832f00fa28c45e484c70f261c541bb8053197e0be42ce8c9f07c608e42d38d7307ca140c51e85b505ea03343be8e650c72068c2e98df5045616ec02f86eb0b89033651c8467196a0524518871500b62f7c62a80ed17920ddc65f800500fa291451a832f0f26131c0298c9f0472169c0f583b70a4e35ac1df80e90a5a167452382f901fe3a1c3868dd10b6a399431c81a31bea08ac066893f0a261da202dca45000a291c51a805b09a607640ed812680b728e437b8149042203fc0138a45000a291c0038a350e1a0cbc03e8a31098e1e4c48681710efa28342e981a303221a740c5805b0fe210b41e88621109605942dd4171947a28c40a4800500fa291451a832f0f26131c0298a47121a1c342e381a311ea0e5c256817082cb150c19a41499466291451a870d000a291c0a483f503a220c417c8017032205920a4ca33029228c45238005146a134c52281d903b6049e51e8489024d052607f8a39000a05243be8535148a291c0038a350e1a0cbc2e983bd03460e5c51e80050082064a0d1c1d903b6120451e4149829228e40028a470326010451e4053947e014c27e4193800a28cc1228a3d045a024c2904149946a0014522832f0e1a291c402846f03b6076409384891479049e2978a3c81cb07ac1db85270a5a09fc0c981270a660ddc1d08cbf0a7216742af407d948a001407f81a3147e01f451e87f5148e224c4828a35087616d4301814913120aac072825f07ba11da0d1c005148e22b40ec81db090228f203ec0ff000a01f40d1800500fa12fc52341a3947e27944498a4707ea219c0b2407d81fe28e437b81af148a01f40d18426835f28fc4f285130481068e5228005148e22b40ec81db091228f20c7c43709160e6c0d74171947219642f9836282cb28c40b685a10ef220120a4c45d056210c207fca45148228d421d83cf1479034e10480be80fb10ec51a405b88ba28f201ec27708e900160028a3d05c628d2002c0051479009e5058328800b29140028a47146a009c51f817105f23a1c0698149148a001451a8027147e034c02d8df502ca1ed42338dbd19c235ac62a81eb076e291c64f80f50a4a0d0403e8bdf01da19cc4d083e3074232a425282f9018a03fc2d78a4302e2290400383db1c6639147438dd11afe21fc732818f00be09bc01e86b51795052625280c500fa2f7c0d18df519c231540f580ed08a2268465b8d6b148629047198e450291068e2e38a44829b10fc117407d894a0be43af8011037201f202dca470756016c007836f058d034e0b28a47004e28fc17c8a451ad6290c0b88dbd19c228e410886f70f6a0bd473285c71bea31540f583b71472119c65a852706823a1c6bf85330742017c4c8887f134203a464f80f480fb1174069807c82930f6c51f83a91ba236f46708c5503d60edc64f80f50a4a0d041f183a10a7214742b780ed195232fc6bf887f1cca128472e8e4d0ec21f4c6f68ddb0afe26442a5880081a705340d9403d88ba291c25282f9146a19f462a857f1322003401e82ef0036008406983f9036e262c0a4828903662f7a013ca3d03460b8c51a4007800e009a0d1ca3d148a291c0d184a502e2290c0d6c45d1482291c1dd887d072e08ea0d1ca3d02ca28e4375817114821fd44f28a43148a11740d182b31036207444c872a8347291422e816514721bac3da8a43042205c451a83bb035a283450581a3079d06b651c86eb0b5e1eec431859083471bdc4828a410fea27941e880b3089a192430d85c1031616ec427884d013609743c68a5313da06b20b8ca350c2228f20b2c00502ca28e43988a3c82cb))) (q (ReplayFast.packedGroup 6 0x3152077c2f908e101f651f81b5146202642ca8d7f14721efc51b84c7196a2f241b5846703fe35ac06c8ce3068237d46de8a3f146a04cc71980ef103a206c73288eb148639142fc85a307b6374417c84f9077e14dc4d083e310fe0e840978d9500360fac03e8821103e095c51c8a470ca2137c4fc840912c611e42548641148103be5188a3f0132036451b8a35026638cc48685951afe1c5465a8bc906d628e423381ff1ad6338c1a08df51b7a1e6c47a88d91ba20ea45218e4507b639941468e45147e0ea451c87bf196a0dac23381ff19c60d046de80ef0be60c2c23740ef97be049c1df853713420f8c1d082390afe03bc36e428d98ce13e41df853713420f8c43f83a1025e08e4010801b0afe257436e8c55052106d652082f908e103be62a814881b328e451b8a310b421e4c4868a45147e26b43428a350c220a341598aaf08c2290c52087b3146e1bdc518879308ee0e5c00381910a460c2c06c81b501de179a146ca3f146228dc04c8a390b421e4c4d68683054e05ec37b8a350c22290402087b30236290c32c83151472291451b8a31013216843c989ad1486196437b8a350c2229041ed8e451ad632d45e4836b08ce07fc62a827f077e14dc2968e330d0a39946fa8dbd147e26ec263807b1ba2163c6bf82f905ea0bfc25684b10d2e327c1f58ca90a66014c1d0828c862b28cc03180d281df03bc09840d387660be423b83970f4e120c24d879901d6034a153c76b054d0c4e6bf8d6b179228c436e8d730afe361c1618147062314746e2823505b21f4a04cc2c701310ba652883ed05d10c1e17b877f0ce221ec2b442e98712089c42c425994621adc1a3424789f603642f8848c813328e452282ad147e0bf451b8a31146a0c4451b8a31179236f45228a3f05fa0ab44698e65147216141748595098e13e4633811b048e28e451882fd1486072c4698a410f2201ec342858f05ea11bc2568098848f338c18383a9146e0bf452189bb1ba235ac51c846717920dac65a81ff077e14dc29689a107c60e8429c87bf03960eac4698e3314820ab458384a708de22a464f8483095a126c18584cf1952024c10486dd06b21fbc6b9857f063a071431f8c5503020c54123828510ee0962188ca3302f6032c0c0811b00c609ac1c4868f07f211fc528845b067d05ee51d87b302f50c1e521846f032216d425688570bcd0bfe40a83ba85eb16ec23784ad0dd90ba622e82ad07750b9e51c87930b420d0c28589ad0d0a19c2171ca310a860ce2038c07110c61aaa16cc3a90fed0b0e1d4853a8537272c0ba42978c7e14a414b429980c6046c34741a3946228cc38a8bdf179232a409381a2852f0a1411a41938126064a135c3a504d50a3643f812e8513375c00c8968825f28fc6de83a9025d085e0768ca9179228c465f880107aa01dc10b427d81ea07b2138c26111690126174804884d70e0c1c0425197920944518426198ce2f2451a8c550632020a123cbc9048e28c2024c0490199091e5198bdf048d09765fb8bf50f52187c137425981ba08d65218e450469020e62a808284a328cc5ef87150221092e31781ce81072f24518808310a9091e38a81348107198c1d785150106105a122cc55075d085e20b83ae83530f0c3924139878a03a201cc89300b6291401c8a3b146a08945218a3d0a5e091c30883cf05560b6410b847714820f4448283ef07ee1fd44c48163028604e40d481a6829f15fc11c403980b628ec51f8a3d05f209746de805b19c6092c51a8a3b044a053c51f8a4304b202f46fa8a3d048a126c732824705c600e46b58d7f04a10976123846e84b3016c51d8a3d146a0894123821684a30be42388a4107b6391471983a9196a28e423381ff068211dc0118c9f09061f1c07a853301d20e844d0887f132208e44dd8dd082ff05fc400424d929215ea125c1eb057a314c1e68bde848f07640ed876c835725b40d58616846b22f41ed8234848b28f402d8a33147609140578a45060e163422e81db0e7908be1928d7304ea361c28e898f0ade07dc11742358ade08d202dca3d146a016c5208610847b06dc130423b9bae01cc4b4412781da1984093412f8a72264428e863f0ade1f4c09742398a7218fc28e83b0846b06fc72e823504f508be0df87d3045e09ea11ac297036d08be3c081b6845b0a342b8422b9bba37ba111cddb0a81083e6ed8dee83ff0edc293400b8016149a0f6c3b70a4906fe743844283733a1c1dc41b79d0e0e1a0dac48506b506ce4538456805f00bc51f41af878228e2011c2f90a790076011801c835b097451d41a389da28ca0cec4491465064e432844682ff05241da41718536088a0b2c5b11479052613f8376824f09ac4ca40ff89e21702072c3a10a75033622282c280b7016c522405f94721bdc2f6405b946a290c523805f147a1844297887d094a016a02fc00514860bdc1a18337148e28d451c864d1376142c4db86f70f6627dc51985d1030e159420d880f147a062c02f87f1092e1c5c38985b50c22058a03ecd9500e6208440f80cc80bf166436882ab0bf5016e52281ad04a1014e51c8cb508ce10e2003c3d1085900165218a45146a00141258a3c800b291c03e80ff000a291400383f503a20be451f823b1479001e51e80e500a6016c0a48a390f6a291400280ff148e001c51a870d065e01f402085b50a5e0f3c35682ab087e) (q (ReplayFast.packedGroup 6 0x66462a8c79062636f40a285b680bb29040148a43146228dc51d8a4500e21c9c51c807d072e0884011834909360d3c1a689bb147a01741e7879705ae01841f6402999c635ac5e4836b00e2327c13e8341146e03d407489a107c628c451d8727148228e403e8467196a38cc6e883a9148639141ed809f17c2399401484f919521b746b983e50a06049c5188a37147629140388727148228e403e822702d628f2093cdf50472112c45a82608053399404f8be1148228c451b8a4514860f6c7228a3b00e21c9c51c807d07520be46e88ce31ad62f241b58c9f04fa0d0407a80e913420f8c7198227046216344a185971bea11bc44980230322126c0148dbd074208e42bf8a3d0dba0f3c6548435023e049a014ca391462243451b854f09fa1fd43148789005a190431d80070ada00a204fca41146228dc52183db1c8a28ec0388727147201f41d48dd119c635ac5e4836b193e09f41a080f501d226841f18e33046224342ca84c70bd2163c27c8ca90dba35cc1f285031cca027c51b8a451462290451d80710e4e28e403e822702d628f204fcdf5047215fc6de89e5028a13f43fa86eb013e16ec0cb884882d7032c17c82ad04d60ab414c887280e301c43088a3c8173290c5198923146216543b581730172143c2dd4071948228c451b8071081e28ec17c83f502d505ce5218a33124628c42ca890d0f7e02e44fb81fd02e61ac44bf825882d701c451b8a43137628ca097c2c3062101c6097807105f20fd451d4071825e0ea45208a31146e290c1ed8e451cca01c46fa8dd11c6628cc38a8bdf19c635ac5e4836b147232d423381ff068207e46718d6b146e28e42338bc906d632d40ff8341025e0ea45208a3114860f6c7228e6500e237d46e88e3314661c545ef8127077e03bc4d083e302d61b746b983e50a0608e451b8ce314622f7c5e48a330e2a049c1b583bf01de268451c8467196a35ac6b983e5089622d462a8c9f075d07e627c819d077e03bc36e89a11ae60f8c1f285030472112c45a8c9f048905ae64f8ca8825f28c451b8a4302d628f2038c2c71cca338c6b58bc906d6291451b8a31148200c4473804f193e09f41a080f500e223fc4d083e307523744519871517be28ec51c8cb50dba119c6b983e50a0614e451e82ad0236044409788b51b7a21dc2258dc51bae051a0e1c8b50eae08320bfc34b0eae31540bf41b5947215943a58300836327dc32c87b30945051e7198297148103be64f8672806300c451e407d846228fc027854f028a218c08588eb038501c65e48ca909f100c651a814700fa28dc0778513146201c4163803080e3168443589410e0201c20a3c61100fa28dc07780311462144c5208a4308460be41fa40ef946a28ec0188a31146e1844521826902d500c60188a41146a1842069c98f00362f245188147131e00844ae4031946e01f451889170a9e00c442e85a50fea279429f8a390ed62914069807d00621fd45188a3713ca28e43b5840f148a153c46980ef05fa0ab42d08595147628cc0c0832d094d03be51a817b14860bdc17389bb14661c9c2da82b70e55034e069876b0b2e1c6c3c4863b0c820f242da85a881a7236438487290f76206c1e48887111222144758a43036216ec24c82e1113207e2018c07d146e03bc51a81b5147228c4521817b039600c428986f70f660d0c02084230ed2042c15983c9073a046c519806301a500c65188a3700fa28e40da80ef146a37d462a891702f618447198a4307b639147328d6b196a2f241b5846703fe09fc1df85370a5a27942a78ce313420f8c10b8727193e08c415b803119521e2436e863b1ae61da41f285030f3e091a10bca311466131c2da8216848f35fc11740ef836a37d46e88a39146e01f44f28cb517920dac23381ff1462153c6b585970b4216542cf8ce314662f841a0858d09f20efc29b89a1193e1c6c1f18ca904c21e2436e88b50c7635cc43b83bd07ca140c0fb83a901de14e43e98e33052a399411a41b59472291403e8a3714620ab45218a3502f6184408d81b5025f28dc518812f146a0c1452182ad0fea245c2a785b503f2085c51985830196018c1358389065a1a3c1fc421794721bac3fa89e5082a16ec2db85e7040601b44b58856836b28dc518816b8b6a05aa097c305055a0eac48b854f0b2e23a41c08601065600b41dd40d9937628ca03eca3f00fa0be4252846e8133091c518407d947e01f452082f908e101f603e8be1146632d45e4836b146e28e423381ff1ad603646718341147628c404c890d1bea36f451f8a350e4e327c1188221044e03d407489a107c60e840778e33036a0acc40e881b023639946bf8a431c8a21fc1ed82f9042e37440978d9505de1e7c410881f0d1e0b8c258872a836b28c451b8a3f013203640778e331b7a32d45e4836b1472119c0ff8d6b19c60d0403e8a33193e03d407489a107c60e845f08df5036a165c2c684f919521b746b9857f0586147473282350fa60b646e28270842f290c32c8bc906d6119c0ff8d6b06820f8c1d08a310ed627dc2dd87cd18aa085c6b9857f1b0e0b0c28e82350fa60b646e286f3131e22d412e83ae84e309c437941b5946228dc51f809901b203bc7198dbd196a2f241b58a3908ce07fc6b58ce30682327c07a80e913420f8c1d0890d1bea23646e883a9148639141ed8e65047215fc36e8ca904fe) (ReplayFast.packedGroup 6 0x7451b8a3b000a28c43c9802903a6168424788e7148629041a183b319c21b343428035007e06840f380c900b2082425a8676806b35ac0148a37148600346b986f308ce22d46338bc918aa0c6465a80350d0a072c3d98a31146e1e4c2d08a41068601c401481d30eba16ec097403597c2327c041401d947232dc54e803f003a031464f80c9006a07042e440318052291c01e81d3146e28ec0028a310f2628cc0068d6b1b7a33845e4836b09f20efc0ce88ff134215fc51f81ed06820f8c1d082c3087a18444868c5500d60be41d48e65146628c42c98a370d6e01ec52086d91ad62f241b5800509f20efc0f68341033a23fc4d083e3074238cc2bf8d730e2a2f7c6338dd1148639140a382391bae37d46e283ab11da239c46e86f300a635ac6b98a37000a1a0c34287b71462164c633875d0ba210442dd86d3041203fc01885550d4625fa029ccb70386327c071403d946a1844523802903a207640ed8489007a290451b8a3114721dac4868a3f03a616d4297873d084e290c1af82f713ee196439b81b50412015c0148a3703a228e452189f71482196439b82f700a628c43b5818d00b21dcc063818703360d0c10c88a30fb9015e154826304ee10543958187047e278423484fb00ae21043e087af10a60dfa029ca37147202e201ec03d0c2228d201eca3500a6291c01481d903b61224722811b1cca290451f8a4307b638cc1d48dd11ad62f241b58c9f04fa28dc0e880f501d214b451c8467196a36f4011852f0e7a109c63384f908b610fc1298ca9023e0f8c65f83a10a7204dc6de8d6b17920dac5238029193e09f451b81d101ea03a429681d903b6122427c825307c60e8439e845b146229042da803d084e28fc52187a70046014c7228e6507b628e40e58e3305f20ea46e881d30b2a131c3df812f0b76150c3ae81310302032c1c183ed0cce1e4c0138175023a071c471805c826337d4098413797c204442d38d730afe051c11c8dd71bea37140c086f307060fb40e284ff18a904c6006814e825f29042d1858f0b6a210c17f4053947e0ea46e88dbd1ad62f241b58a470052327c13e8a3703a203d4074852d0346014c1f183a10a7232d465f8a3114661c545ef81d903b612247228e651482290c1ed8e3305f228e423380230a5e1cf42138c6704a2116c2d38d730afe051c11c8dd71bea371437988b519c607c41c183ed18aa071427f403d831a00f420a41279ba20ea431f40f3848608dc07580be81c72f245188a3317be1c541d740d3947e36f409740298052291a04fcbe11466130412540319afe00c2037c149197d00c66c380d2805328dc0148031013e28c423b88ad00de0fdc51f88670bb6038a04fca37006229040148a311486049c17c80950bb611bc252869d1471025617c83f707f602542568a390dee1ecc0ab4031806228d451e861080df22b451f851308ee0fdc5188825118205b2018ca31146e290403780290062027c20784a5072d026617b8a31121a1e4c2a4889b10f61dfc16e867080e328c448684fb00e2026204fca43148228345058a31121a28e437b89f70ed60d0c20d809f079219c40f98af909ea211204fca390ed61bdc1a18671083607cc43c406f947a28dc0148a411486049c03784a5072d01be6b58bc906d628dc014800509f20efc0f6803100de29045188a43024e0be4077852d15ba0f6c7228e331cca28345058df5147232d423387b301e60fac04f8c9f1952014c65f83e3026228e432c80db05e904c65f082610b4e35cc1f285031afe08ba04fca4314721ecc07983eb1ad62f241b584f9077e07b4520812705f203bc29683a907b639146e88e331bea027c0298c9f1951027e04f83e31b7a0e8411c89911afe21fa04fca4314721ecc0798a41024e28c4486809f06861e4c2a7851313ca1fd431b84870216033c09b84b3105e0f4c45b818b02f20d9c30c82b90e69049e5188a3f0a26108a037ca37006200a403783050bb628c446988d7134611dc51f8a39095a290c1fb89170b56106c51885a111ce0792037c21d00dd03fe03d84c481bf0d0c06d8306816b1174332409f867628c2037ca3d148228dc0148a31148a00c404f85a1148628e43d980f3146a243417e82ad0f2601bc5188a43068624342d08a390f2601ec2ba818b11da239c06d875d0f4901be5198a0b11da2834473809901be290c37b879303161fc403785d10a8606442da80b481bf1b342c1838902d502d619a847280a3014405f409f946228dc01888e7009d01f63ab88b480e30b8c1e4406181aa03fa02ec1f308e500a651a8a45147628dc518890d005210ec02e842d04d212941868a3f059202d202ec029115a28ec0148a4500e228dc21d8031085a28e43938231147e05145188a3f0a9e0d7c486847707ee1e2403088e50a3608044328131019e290c256865700b9018623b83f7146228fc2a7890d01bd01765188a3f0a9e1e244868169097a23ec0a886f911d6062c10087e90cd100a651d8a31146e29040148269061a013a014ca4119c635ac5e4836b00e2327c13e834101ea28ec3938a37146228e4074807d13420f8c014876b00ba319c27c8ca90dba35cc1f2850314860bdc4dd8be100c228dc522807114761c9c51c8a31148201f451e822101960bf4156821504d6046c12482e908fe129a030cdf5147a290c7328e33148228ec67183cf0b6a)))) (q (q (ReplayFast.packedGroup 6 0x32d4005834107c628d452281d903b61cf409b83db0c2238cc6fa8dd107520be408e8dbd005a0cc427184ad1afe1a1c07783eb0262215c3aa40a7814e06120b4c249050203ca08fc8570c560fac400811e82cf074c00681af02bf1a1c1f580ee82bb0894133831b03b9056e52381d104d1054651f85cd0e9224143fa873a829f28e43df81cc8293076c0ec873c825f279448287f50b7103f64dd8a33015e28e432c8a47031e22b41f082f90046076c0ec849b147a04bc244843301f9051e005852d08420ea46bf85330f92031c31f899110fe167464f862a828b32d42ce8c9f0c5504e667189a1193e04e209dc3a918ce28e42338cb50016108405c85370a5a02c464f862a81630f8c3e48a3908ce031c08e863f100226440588ce2826f290451a86111479049609280a8826b241440d87e90a8d04c651c874b03960894133831b03a6076c0ec839501ee168c2448093095a28cc3648204825f09b425c411d87c6047208fc68701df01dc2df80ee819725a406580dc81fb12b41a7834901fa28cc02c8738807300e452340ed8fee118c11540a397be03b40518a32823b1f242bf80ee81ff378c6f2830302b6114c46488c31392175a07ac7930fb503266eb822b0fa60a541cf822d12a20322068c0d1054503be31f80c681c704ec0c440df89f20f0a05cc0b907850026490800881bb147c30240d3837a1b0a067ca390df6236a065c0210036100a064c09f016a08f2038c3a900e1031e3e982950ade026413d88bd013e06da062c355039e35d40f140b988420af42ff40b59cba06e204fce5d0e5902766ba83e4813339940df4085875a088a041c3a1044501ee1d6853880ef0f9c29c407187ce14ea036c14911fd01ae10583e880bb263c6e340578ab228f201ec03d02fd014e37b81b08047008c523403d89f2104a01ac3310cf100a651f89e510c60dca00eca39196a119c4984005947a28d43088035000a28dc00e851314621e4c2a789170052074c52085a1019e279416040358c22007451b8a310f2600a40e985a1148e00142a78917019e144c52089e5006a2a7447d8241126a290c17c810b0fae0d9c0b387410326104201ac00514821fd451b89e51c6635ac0148a310a9e007401a8a47001a35cc3c981d30b42123c7328917019e121c5e4836b09f20efc0f68ce1068228e429b86cd081a2684341809d07c60f943eb87d90a061b641f5803d11da16d42b6403d9bea39146bf822e806b184451b8a31000a153c48b801d0f26168406784870052144c0e98a4113ca291452381db03b20904255893509120eec08587d702ce07441af82f91472072c01683310f32138a00ec029147600740e88a46803b28c4002801d146e28e43b586111482290c4f287f505ee16d4018c4150e55007601a8675146205746718a3717920dac51d8029148e327c07a80e913420014308800d1ad635cc1f28cb51472119c0ff834107c6140c13a8c551c66290473281d903b637442a7891700622f841d788b510ee07dc142823501ba1db400e4035947228dc51880050a9e28ec52386111482279401481d309b21fd452181d903b629142448659006a24fc49e88a907760f3c2de89d5005a156c0af810b0b6e0be419887d70aba138c0c581670f3100d60028a39146e28c42a78a3b148e184452089e50052074c26c83d719c62f241b58c9f01ea03a44d08a43001a35ac6b983e5196a119c0ff834107c6140c13a87f503b2076c52284891cca374402b8005147228dc518854f1476291c3088a4113ca00a40e984d907ae338c5e4836b193e03d407489a1148600346b58d7307ca32d423381ff06820f8c28183db0fea29140ec81db0912046c7198e651c8a374417c803514662f8402988b5089608e46fa85b5007a0214432859b0ab9015e6dd804f09e6219c0a380351bae2f846e2864700a731545208bc9146209841d780b5133a105a01ec2f914821fd44f28a3b0b6a060406584150e560c7c1c183890cce01b43478742806b291451c86590f7e04ba018ca310b2a184a00ecc67026900165228a350c2200f46708d6b17920dac0148a471b7a001400e8c9f04fa0d045188a3b0b4228dc3c9887d148603d47328a411c660bdc06f834300e23154006827f1ae619cc4d083e30afe0e840188cb700a600a45238dbd007a001400e8c9f146228dc51d85a10f26074c247887d1486290417b8031196e0d0c06f8be1013201c4297826118ce046c51f82fd19c235ac5e4836b04fa0d0407a8c5504fe19cc4d083e3074200342bf82c31ae628cc7198a0d141639941dd83cf122a16b422d843f08fe047c0e188771b8a0b641428235006a01dc3318641026a101c2bd87530ea235fc14182ec80a737d406986f30a5e31545f08bc918ce098404f81fa806b35ac1f584910a5235fc126403194761b343b585d0803b28ec5188a3714721b343b586850d061744308877f0792290426d8a42800b00f46708d6b17920dac27c83bf03da0d045238a3f075237447328dbd005203bc4d083e3074214e43088a411c66001415682b1055637d416f851d0afe049c3e98234800b291c51b803d147600145188793005216847228a43147e0ea46e88dbd19c235ac5e4836b09f20efc0f6834105f203bc4d083e3074214e40188c671cca290471983db068601c462a800d063235cc2bf81470472375c6fa8dc50de6) (q (ReplayFast.packedGroup 6 0x51c08e82ef05e20034031868f08dd00b61d98a450b32291c17c802d03b2076c12f847505020c8c05f402d876629140578a4705f2089410f8063094e092423f8327065a0cc41e780bf005a0fb43d883ba81c3036c1ed808b00720d0c013802314721bdc3d98a45146a004c2338cb51ba235ac6fa8c6714662f7c51e829b084202e430885371c6600546de80cf1afe03842ce887f02763912070cc9f0c55033e51c897f019e04b41e489ed05f61b6a00aca3905361bdc37583c905f62204342833d0452272400a40db946a29043088a3c8117290c7228a35148e08940758727001a02bc0708e3301b637d45228a47027235ac1ef83db1472119c65a800b19c60d041f183a91ba228f46bf808b0262057a075c1391ad603ac6bf887e81d739140708e3301b637d401c8bdf084228e451987bf07b619646b58467196a002c6718341148e04e41f182f90752374451e8d7f0116059c23784ad193e047a070ca350c2228f206dca351482184451e40d9948e0744237406990ba1fd448289e5148e20c4519806914860bdc39585b5147903561a180db0611034603f8379024900c652381d104d1008e51a81370062035401180d1148d035651f87f513ca025451e40d185f20fd2018c137146a008c01880d1147e24144f285f70a9a23544728287148e03e4086883106f5034651e8a35148e1294063ca4703a211bc00b85b5014d00c60118a4703a2129417c846e804728d409b80230062291c51f885d025e010405383d1147a0f3a018c031026e008c51f87f513ca28d404a8a3c814f28fc3fa89e502a204cc31d81631485025630885b50c92290a018ca47006228f2021ca431c8a0f6c0634031946a184409b80231b7635ac6fa8031011e282c3bc877d141a290c51a8a3900720894057831b03960d0c2da8094806328d401c8137004628cc0188a0b0ef228342da8a39039618440308a428063338c2da8a350c2204dc0118a3f0fea27942e680311036207420c4031946a18446e88023147e04dc3fa890501aa0f5c4f2854710c600e46338bdf0172108429b89a11ad628e42338cb5001614b462a89db1c6617346dd8df5148639141ed8031023a2f2c02140958b9a0f2451f87f5120a279451c8547089a220c08581f3012e137c361896512e6080a047ca35148a02bc3088e331ba228e42338cb50016089467187270cce0a9409c8341001a09241e78435087e290c722836d07b60472030ca390f7e06bc51f87f5120a27942e68343079205442268061021607cc15a897309bd010e05188008047008c5234007800e16f4021802c809b24143fa8060804728d409b8df5004601040268a3c808328e4326815d015e0102026c3a91ba228d43088e331ad600e46338a3908ce32d40058c5503d6198c15f83c30a6e14b4320867f011e01d45218e45028a022c3b3877909ca1a5c6de804d012a291a045ca350c2235ac01c8c671472119c65a800b18aa07ac33182bf078614dc2968ce307523744719867f1472119c65a8d6b0b6a327c3158801023a36f44f2865a809b003408e404181b2290a011ca3d009a28343be87790ede282c3b38a350082008a043c91f0435008e5228611147200e45218659029a0f3c2da8023086a0da40438397032212b420d80f106ae13bc4e487a70c860acc48080d10ee9021e51c80390cb20524082835f04221f12026ca351486089402689bb146605cc393404d875237446b5803918ce28e42338cb50016338c1a08a350c2238cc09b8a4307b63914020822518aa37d42da816b06d21c9c1cb8c9f14662f7c25683c50842276c42b80e90c560fac1fe89a1100221541f183df116a147c0774041947a029c506877d0ef21dbc5058add147204dc5218659127e01044fb850b02c206d42dd83c903e607840c581850ffa084c4e488b100bd010651c8a430cb228d452283cf086a029c020877d0ef21dbc0a6822505f2008c0758023026e290c49f8a390072196449e8a35148a0f3c21a80a7008228343be87790ede282c56e814d044a35ac6fa8211009a290c10883eb18ce28e42338cb50016327c1e280e90a5a35fc29983a91ba219641ed8e45146a18447198c5503d605240b3835f10fe0cf43f3808b0b7613e421082bf0ace2f2c5ef84c1003e1e8c18585f50bca021c1e5404d872e12b424d841b029e1d1c3a681f30b760f240dd85090a1e20b440b804d031627244ba80e10426294c0bb812a81d728cc1d98105043e0e5c031824906160e4c07583ed022603cc0498115059a0422082ca3300822914103814906be116c2328104814f28f46b5803918ce28e42338cb50016338c1a08a35044a04dc6fa86110b6a38cc5218e45014e0f6c32c893f02e61c9c1cb8a3317be12b44dd8777084202e46e885670a6e0ea42dd83c91342327c04d862b110620040b640a7946a28e41128039148639141ed865902d226ec51980af0e4e0c6c0e981d903b61cf41af80a682d328e401c8659146a29141e784350c2238cc0a6822505f205a451c8467196a002c6718341193e0f1407489a107c60ea46e886590f7e35fc43f81670e4e0e5c5ef84ad0842047a0b4ca330e4e166415283b303a605a412f41739472290c32c81371c8a28d452281d903b61224454816b137627dc5198737054a228c3ee416d9b7a04720b5c00d1ad6338c64f83c501d226841ef8a3908ce) (ReplayFast.packedGroup 6 0x290c0008a4113ca01ac4828013035a28f403c80170c021d2438e807d8b6a206203cca35001e28f42cc803f094a11ba03bc51d01da1f4c45e8573013209ec0db809f04a901ae51a806b147901b651f8a35147a01ae17c8091094a16641d98064801f28d40078a41147a184202ac66300d9003e521806b147e21743fa81a51116223c04884a5115e241430080810b9a000451d8343006e28f435083c9031a0ecc02a8455001e01e4462835c80db319c67081cf18a901ae17c8091094a28d451e83b30b320192034c0350cf20c5c48a405590ba1852027c6290cf100de1a18670804725bc0354013822e000451d82430f6e290c51e8069002628f40368a410c2228d2009c011094a02441d980130202162402a81ef03ea391401b8001147612940fa8023060a005c33687b71ba21ecc02786111469013e6fa8dbb0002338451d805b18ce2f8421081a913420af41ff8cb7148238cc1ed804f146a31545e589db00de04f401987c90a3a15bc04c827b036e027c45e87d30c7e35fc0b240758af60162038c0071bad0166142805880db01a451f885d120a28f4521800114761ee43d68aef06860bdc01382af0b9a1fd44f283370ce20f2409482db146a0784170899913721904254861080d716fc175806a80d328f425280910766004c17c8065922a162c212828106421f82031c07b0dea01da030c63f0fa622f404f81b704f602d42b7851d00e21bd404240418afe1a1c31f89690fa6375c1cf804080bf0a146eb80598ade14a402c4009941a0022020c29512a208b40204059917a010604c8040808f29041ed8e331ba236ec2bf80830a3a15bc04c827b036e027c45e87d31afe00aa020c09f036e09ea01ec9db007a1a1c4b480cb0042006c4a9402b8d0e37440154039948e02442528741064e0fe2009c00114760164056816e800f25bc06e82eb12d100060098a45147a072451f8a350002184452089e50fea0252000c041148a28d400980bd044a0c6c51e82ad039228fc5218659148e0c1430885fd148227942e6800106860f245228a410fea0e4415688a9079e16f40598163071a26240a188630216069c2e8809701a500065228a47146a00e44188013147a0ab437081c90c2229042e68a3f0fea279452180bd060a17f41c2838f0082089418d811b0756196413386930cce03040e982490d1e20440008281000e13842db8065103a02fc42e838c8073004c5228a3d148e0a740e48a350c220ab418280410072290c32c8a33008e1bdc14d8a41004e16f41fa8060808f28d40098a3d148a072451f8a470c2229043fa80bd055a0c142fe8391053a010401c8a4305aa26ec0988a3f1482279445485bd02c6029c31d88e30216028404d882c808328e422c80128057010403a802a802728d4009882b147900c665b80511472319c03e824e805737446dd8a3f0c7e083c144867a8047011c01540138062004c011805f147a132202fca410b9a0f241a18a428047291c02f81d1002628fc4828023146a20c4519830d09cd017e018801300be29042e6806307920d0c5214063948628f40098a3f00be29043fa8039006228d44f280950b9a01a443185d1147231540138e330dee119c65a8dbb004635ac633834307b6042c19b801503c203d45198be107ae2f2c08b80b900da018c2ce8df510ba37440058be1017228cc08b806d0a5a096c08e8e4480d3004c51f8a410fea279448280950b6a151a02fca3d0c2228d2018ca4700be00c40098a3d147e29043fa89e5094a28d404a80c701b2005c2fb405f826628d2018ca47006101066dd857f0d0e36ec51f863f041e08ec1eb40319ad6338c01c8c671472119c65a800b068200c46e88013147e24146dd8df5146a04e4521804110c6219402f8a411c660f6c3fa8c5500d228f40478a3317be10844ed8d7f0b6a21fc2db8415103a2f2c30d804307ae02c47224069802628fc52087f513ca025451e405f946a184451e4041946a01043088a3c808328d40098a3f148227943fa8041012a28f2020c013148228fc4f285f7146a029c1e88a3d079d00c65238a35002628fc51e885d026629042e6812f0b6a029c0348040802700c4011801300fe290c02f80fd1489017e51c89f70dee106c32c80090a161ecc3268a4105ee009c1a185d1079219c419b89ad11b2078438b87131202014c02f87f11372058a03fca4700fe12fc521807f002603f4522407f947a29140ad8a390026290c4dd8a33015e27dc32c8a41148e28d42cc82a501821f7415588a911461cda009ca4705f2004c0e884a508dd01be5f0806380de3152028cc6713b6044430785148087028c3318956805b395472b84050d1a107c03f836501a202a40918a508027290c0118a39011628d432c80db01c2004c51e803914721bdc3d98c5503d6291c17c8467196a319c1d98c9f078a03a42ce862b09f2108415f8bcb17c231e463d84c1003e20ec291845f0d4a0c3c0288802802735ac0098d7f10fd004e07080db07b628e432c808b0dee1ecc51a8d6b1bea391401680db011600e41a18027004628e437b87b3148a28d40098d6b1bea0a6c1088015019e36f41f58991024e28e42338cb500160ea46e88a3d0c2238cc021807b02aa14b40748c9f078900b65f0803918ce28e42338cb5001602e421085370a5a02bc5228a47029a0be41d48dd1147a1844719802d1b7a))) (q (q (ReplayFast.packedGroup 6 0x119c0bd8bcb196a0c640218801006628f400483a91ba200540008a3b000628e452186f700b6039c0078a330c660f6c62a81eb19c201ac1678c67078603a44d0846702f62f2c65a8319008620040198bdf147a00241d48dd1146a0ab4722814b0e060eec64f8d6b01ae01441ef8dbd116a01ec4c880dd024e017a00acdf5002a36f46bf832507e2018472240198526290200bca33010e0dfa009c1831471003e51e8003147200040bd8bcb1486002417c8467196a338408b81030766003c520848504da004400b80011476016c51c8a35148210ec0bd87b30dee16bc319848f0b0e1e5400a8273004a050409f80130311005e5f0806f1002000451d805b000628e462a81eb19c21bdc03582cf18ce0f0c07489a10066290c51e800f148228d471a81031bea002408b817b17960ea46e88cb5002e008400c8073003635fc1d1895d064a065401180611c89005e5218a3d001e290451a8e35020637d40a6819f000228ec02d8003147231540f58ce10dee01ac1678c67078603a44d08033022e05ec5e5865900120ea46e88a350f66119c65a84ad0616126c20d80f71c8a024c3a7810f005a1e8c0ca809d00f614742b7809904f606dc04f88bd0fa6049c2df8c9f0189004e05580448023000451d8a390dee200c08784ad0e9e106a007c0011476016c0018a390dee01ac2338cb519c2003c4008c9f0c55003e0008a3b000628e452186f700b60d0c670800900d628f40818a351c8a0f6c0138df5078603a44d08c5503d60b3c17c83a91ba21ecc0198d7f064a018c0078be10b5e084414d80cf0b0e00541f58dbd07e201040308d6b1c66012c2208399053e00bc2428273007601240c4400f800233840018a3b00b6319c51c86f700d60f0c07489a11afe0c9462a81eb059e00cc521800902f628f408b8103146a39141ed8df507662f2c1d48dd10f6632d40078d93004201cc00d895d04ae065420d8511004612b4049806108d638cc16282cb087610aa007c009075235fc0008a3b00b6000c51c8c5503d6338437b806b059e319c1e180e9134200cc6e88a3d064a018c521817b022e040c51a8e4507b637d45e586590f66119c65a80110192004c256841b01ee1d3c08787a3032a003c4b7805c802728f400483b305f2200c1d48d7f000228ec02d8003147231540f58ce10dee01ac1678c67078603a44d080331ba20c940318a4302f6045c0818a351c8a0f6c6fa8bcb08ce32d403080c91c66327c02888b512de01740078949003e35ac150804b07320a7c06640119796008c45a8c9f022100260008a3b0006290c51e800905262902004ca390f661bdc32c81610a1626dc004864d004e0d0c17b803703e60f242e8833703c2014c3fe88950425003e5e58c9f00ad000e5228003147a184451a4003800228ec02d8003147a003c0088013148238cc6338bdf017210846708017001e12940e98396802f290c00b81d3058d005e6fa8016802729044f287f5120a009c37f8701079228cc2d787b7124621740a983c7141a1dc400986ff0e020f2451985af120a054c3b88a0d148221744f287f5004e074c3db8a430ce208cc28782d102b206cc2d2870f02c60f44027842e80270abc0948561148619c40b182330a1e26e40be82d28023003c51f82f9094a193a007ca3d001e184451a400f800228ec520805b000628f400780111486004c7198c6717be108405c8ce1005600040018a3d001e004c1568a3b148228cc52183430b9a0f244f287f5004e24142d787b70062283446e88e7034a15f4334821b00721c7441985bc807306b4342877b0b6a16ec02640318b9a27943fa8a3b0b5e28d408c82e51052042c2da8095026900ae6fa8017868617341e483db13ca1fd44828a350056005c0d28669079e16d404a84410b5100ae6dd84a51ba211bc0068c9f0ce6019c72289a11afe05540b280830a3a15bc04c827b036e027c45e87d3005635ac3bd4013800228ec5208a3d001e290c1a182f9094a0e5c27081d503ae21f419883bb08ea063406b4011801e29043fa80011476009c02d800314661edc51e852b124621741e38a43020e0bdc01b85d10a1e06b4168878d0366069403483ba801f28d451e86110002338451d805b18ce000c5ef80b9084228fc64f86731342019c7228a4114860f6c0078dd107520be42528e331b7a28f448a839703aa00340198d7f064a05940308df50756048421282810149003e0008a3b00b6000c51e8a3f05f228cc3db85af146a290452180d517960f6c7228c6717be02e42108ce1193e019c33989a102aa35fc49183a9094a38cc0a68dbd18aa0e5c48a81d510fa003423f83bb11520594227845b01ca25b40088a3f072e327c1d48dbd18aa28d40008a3b00b6319c670838b075617f405d80b700ca09940b8808903d2077c6b581c1196e332c01e8057001d00466fa851d0ade026413d81b7013e22f43e987f7000e00c402a865906a20612007c2d900e9000e51a8a3d0c2228f400780011476004c51a8599007e0ecc00886830d0a02442528a4100da042c3fa89e5007217340d285d1148610442dd8209011a1f3c1a9899307b20aec1b8800301c501b651a8a3d0b320ecc04884a5147e0be40324039807e0be401c406b8842158c5f04013802628f451a86108027290c035806d120a29044f2801300f2005c51e86010e921c3c03e401380da) (ReplayFast.packedGroup 5 0x345e584f9059e037c07489a10066374451f8a431afe059404183db1c66009c3d986f708ce32d400780510d0a22d40d680070f1a03b46eb80ff00b1004e6dd8dd11afe05940418013067a22a4156829f1bea35ac02340138b9a0d0c1e48e33147e27943fa89051b76119c2dd810b032e06941fe833310aa109c45a82ad000e37d403b4011800228ec0018a390dee039c007c0011476000c005800f147a28d451f89e50fea17344828a43068616ec1e4810b034a0ccc1e7400f947e27943fa85cd120a03ec2fb854d10c60a1c07c8836801b28ec36680290ba1002e51a8011146a002c51e800d000228ec02d800314722f7c2108467196a33844008c9f0c55003630880011476000c51c8a43001e1bdc00684ad083619640058a33029e28345058c9f06860f240f98a3d00262f2c147877b0b6a0bca009c009001a124c0008a3b001e28340058a331416126c02d8003147228d40a68a430dee12b420d874d035608443d9815707d6391432c814f075233846338bdf017203a44d08d7f064a31540f58421059e00cc6e88a3d00c638cc1ed834308ce32d402888b5004625bc093806100b237d46eb82ad00ba22a400e8799067a233c1fe4011948228f4308400d800233840018a3b00b6319c0058bdf017203a44d08a43001e2b745058a0d1afe0c9451c8c5503d61084167803313b628cc51e865900120be451a87b30dee119c65a84e1193e003442a805118f231ec260801f17961ba41e586cd01261a8c26e849e801b0ea46e880631c660f6c45a8023024e00346fa80611c89003615688e70776391401a80591b7a01c2005ca35001628f4308400b800228ec0018a3900b6290c32c800905f231540f58a350f661bdc2338cb518ce338451e83b30022002c006880108de327c256862b01ee1e8c15f400b8006002417c8a431c6628f41d98011020637d40008a3b00b628e451a83db0cb20ea46e88c5503d61ecc37b8c6719c235fc00584ad01ee391413787a3057e0f0c16780e90a66268419280610b7e1a1c6b5829f07e5002e71983a919c2327c1e280e9134228e42338cb500160a2c0198dd1064a0f6c17c8c5514761bdc27083f700262f2c34e85230ef60fac6b586870b7e018472240138752319c1e280e9134228e42338cb500160a2c0198dd1064a0be418c8e4500c205940118dbd116a0c9c42a80c309d1003e51e8019147a0a4c0008a3b000628e43d98a43001e28cc2d7821105361bdc261848f0f2a005c00980e70cb238cc00a84ad0836053c389871704f100560008a3b000628e452186f700b6003c519863307b616bc247879518aa07ac670806b059e319c1e180e91342)) (q (ReplayFast.packedGroup 2 0xc51c800b0b9a00345e584f908ce32d467080071002327c3154007993e000451d805b000628e451a8009001628f47228c5503d633842e6800d179613e41678c6701be03a44d0803314860c6465a800717c208440094007800228ec02d8003147228d4004800b147a00445068e451b7631540f58ce10b9a) (ReplayFast.packedGroup 1 0xa47146e000451e8a35000a291414f8441084d00065228a3d146a0004520843b079d00060008a35147a10ec1e740018002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4040008006000000090000000000004000044008000000010040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4040008006000000090000000000004000044008000000010040000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4040008006000000090000000000004000044008000000010040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 52, 87, 98, 102, 122, 172, 175, 205, 206, 219, 234, 242] 0x4040008006000000090000000000004000044008000000010040000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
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
    exact (j9.mp hpred)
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
    exact (j12.mp hpred)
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
    exact (j8.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j6.mp hpred)
