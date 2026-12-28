import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ba3546685d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xcbd9031e)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x19222424809)) (.fork (leaf 0x1762744d81b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xffdf83ee)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1de3ac678af)) (.fork (leaf 0x19e27c4888f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x128820)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x17e2dc578a7)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11562326a)) (leaf 0x1e234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ca31452865)) (.fork (leaf 0x14624c41803) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xb613425843) (leaf 0x12589a)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xde19c27847)) (.fork (leaf 0x17e2844f81f) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10ae0e41a)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023fc70881)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xf25dd256)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0xbcd722e2)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x13a8c4)) (leaf 0x1ee35c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 22 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 28 7 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 25 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 18 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(prev h 3 5 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfe1dc33837) (leaf 0x140850))) (.fork (.fork (leaf 0xce12423843) (leaf 0x123816)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ba2844e81d) (leaf 0x153876))) (.fork (.fork (leaf 0x10915f) (leaf 0x105e04262)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16224446889) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xeadce252)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x11a804)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x11c63126e)) (leaf 0x1ba35469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f63ac7186b)) (.fork (leaf 0x15a2744688b) (leaf 0x145e84506))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xdfdb836e)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ba3344e88d)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x110619430)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x6b056)) (.fork (leaf 0x1722644b889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xfadee25c)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xc4581300)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0x10a16f) (leaf 0x12be50278)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 24 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 16 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 30 7 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 13 5 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 27 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 21 3 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(prev h 5 6 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(bitC h 54 0 4 (by decide)),(inc h 35 3 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ea1d432855) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x122814)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0xba1540e815)) (.fork (leaf 0x1422744d81d) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x102dfe3fa)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f63cc69873)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xe75c738c)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1b235c6a8d3)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x11862926c)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1922a444809) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xdd5b324a)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x20238440861)) (.fork (leaf 0x17e27c4781f) (leaf 0x2bb))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x10de14266)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x4e01c)) (.fork (leaf 0x16e27c4b893) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x12d8aa)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xc0d7a2f2)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x13b8c6)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 23 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 15 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 29 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 12 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 26 6 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(prev h 4 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ea39471865)) (.fork (leaf 0x1f61ec3985b) (leaf 0x13be70280))) (.fork (.fork (leaf 0xd212422809) (leaf 0x124818)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x620bc1682b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15587a))) (.fork (.fork (leaf 0xce19431843) (leaf 0x108e0a264)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xb615429813) (leaf 0xee5d53a8)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xb7d68236)) (leaf 0x34c398570a814e28843026)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x139842)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19a2744680d) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe2dbe24e)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1be35c4f897)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xee1a433847) (leaf 0x1358ba)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14e86c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12f82e)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x10b13d) (leaf 0xc7d8830e)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x12fe5827a)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 25 3 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 17 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 2 2 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 14 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 5 (by decide)),(prev h 6 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 36 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfa1d439855) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xcdd94242)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xda1341680d)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x101dfc260)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2023c4688b1)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1468dc))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xe65c5388)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ea3946a8c5)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x116e2626c)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x15224444809) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xdc5b124a)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e27c4b88f) (leaf 0x2b3))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x10ce12266)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x5)) (.fork (leaf 0x1ae2644b893) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xf45e1258)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x11d88a)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x125e44274)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 23 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(prev h 15 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 29 3 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 12 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 26 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 19 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 33 5 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1e6394718a3)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xd55a3246)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x15a29416825)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x154878))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x107607262)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1a22c448889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x106151) (leaf 0xecdd2254)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xb5d64234)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x11e635270)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19a2744888d) (leaf 0x1448d8))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xe0dba372)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1de33c5788f)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11161b434)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x610a212422843084)) (.fork (leaf 0x1b22644a889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xfbdf03de)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xc658523e)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0xee1d439853) (leaf 0x12de54278)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 24 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 2 (by decide)),(inc h 17 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 1 5 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 31 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 13 7 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 27 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 21 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 6 3 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 57 [58, 59, 41] (by decide)),(inc h 35 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfe1dc39837) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xca13424845) (leaf 0xd1d9c244)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ba2744d81d) (leaf 0x152874))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x103e003fe)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x14224447889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1298a2)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xb1d5c2b6)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x11a62d26e)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x13623c45883) (leaf 0x144e82286))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xdedb624c)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023e440879)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x134838)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x5a034)) (.fork (leaf 0x1ae27c4b817) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xf8dea25a)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xc2d7e23c)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x129e4c276)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 23 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 0 4 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 30 3 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 13 3 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 20 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 5 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 34 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ea3b472865)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13de74282))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd8daa248)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1722dc1c837)) (.fork (leaf 0x1be2844f89b) (leaf 0x1568fc))) (.fork (.fork (leaf 0xd619431823) (leaf 0x109e0c416)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x10ea1b)) (.fork (leaf 0x1aa2744a893) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf05d9256)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xb9d6c236)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x12263d272)) (leaf 0x1b235c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e23bc758cf)) (.fork (leaf 0x13e2444788b) (leaf 0x1458da))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe3dc024e)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f636c5d89b)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11462126a)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x18620c21803)) (.fork (leaf 0x1b627c4e89b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xfedf63ea)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc9d8c240)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13e8cc)) (leaf 0x1c23746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 11 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 25 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 18 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 2 6 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 32 5 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 14 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 28 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 22 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ba3544e85d)) (.fork (leaf 0xf21d439855) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x121892)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xba1340e80d)) (.fork (leaf 0x17627c4d88b) (leaf 0x150870))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x130830)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023c4778e9)) (.fork (leaf 0x15e27c4788b) (leaf 0x14d693524))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xe5dc4250)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1f63cc5d8b3)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x13683c)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x18628c41803) (leaf 0x1428d4))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xdbdb024a)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xba16c2684b)) (.fork (leaf 0x13e26c4b81f) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x1338b6)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2023c470881)) (.fork (leaf 0x16a2744a815) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12c8a8)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0xbdd742e6)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x125643274)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 15 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 12 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(prev h 3 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 33 4 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1d6394718a3)) (.fork (leaf 0x106a0b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xd45a1246)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x14227c1081f)) (.fork (leaf 0x1ba2744681d) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x10c15f) (leaf 0x106605262)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16228448889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x12a824)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xb4d62234)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x1388c0)) (leaf 0x1aa34c4a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x19a2b44688b) (leaf 0x146685508))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xe05b9370)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x17e2bc4f88f)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x110e1a432)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x79072)) (.fork (leaf 0x1422644a889) (leaf 0x14d86a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xfb5ef3dc)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x11f80e)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x12ce52278)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(inc h 24 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 1 3 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 13 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 27 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 21 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 35 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1be35c6789f)) (.fork (leaf 0xf21dc39837) (leaf 0x13766727e))) (.fork (.fork (leaf 0xca13422843) (leaf 0xd0d9a244)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ba2744d88d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1035ff3fc)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x11218f) (leaf 0x1478de))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe7dc838e)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xb0d5a2b2)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x13783e)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1f63b4758cb)) (.fork (leaf 0x13623445883) (leaf 0x143856))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x12681c)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xee1cc33863)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x2bf))) (.fork (.fork (leaf 0xd219422825) (leaf 0x10e615266)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x5602c)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xf7de825a)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x11e80c)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x128e4a276)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 9 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 23 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 15 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(prev h 0 2 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 26 7 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 20 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 34 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ca38c52865)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x141852))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd7da8248)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1622bc1882f)) (.fork (leaf 0x14227c4d897) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x10960b414)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1aa2644a893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12b826)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xb8d6a236)) (leaf 0x1101a7)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x12163b272)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da3ac668ad)) (.fork (leaf 0x10e18d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe35bf24e)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x14227c4e89b)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x113e2026a)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x12620c09803)) (.fork (leaf 0x13e2744d88b) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xfe5f525e)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x120810)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x130e5a27a)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 25 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 2 4 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 32 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 14 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 28 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 22 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 36 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ea1d439865) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xced96242)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1422744d895) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1025fd3f8)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ee3d479873)) (.fork (leaf 0x19e27c4780f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xe6dc638a)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1a233c668cb)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11762744c)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d239464869)) (.fork (leaf 0x15226444809) (leaf 0x14267d284))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xdcdb224a)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xea1cc2a853)) (.fork (leaf 0x17e27c4b81f) (leaf 0x2b7))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x10d613266)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xf55e3258)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xbfd782ee)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x126e46274)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 8 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 23 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(prev h 15 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 29 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 12 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 26 5 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 19 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 4 4 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 33 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1d2394718a5)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd5da4346)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xde19c17827)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x132834)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x112a23)) (.fork (leaf 0x13625449883) (leaf 0x1498e2))) (.fork (.fork (leaf 0xb615429843) (leaf 0xeddd4254)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xb6d66234)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x11f637270)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x12789e)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ba3544e895)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x111e1c436)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x640a813024043084)) (.fork (leaf 0x1b22844c889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xfcdf225c)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xc758723e)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x13d8ca)) (leaf 0x1b634c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 17 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 1 7 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 31 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 27 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 21 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 6 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023846f8a1)) (.fork (leaf 0x1ee1dc39867) (leaf 0x13866927e))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd259d338)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ba2844e88d) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1318b2)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1a224447889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe9dcc252)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xb2d5e2ba)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x105169) (leaf 0x11b62f26e)) (leaf 0x1ba3646a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f63bc7586b)) (.fork (leaf 0x13a2444688b) (leaf 0x145683504))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xdf5b736c)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x2023fc4087f)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x10fe18268)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x5d03a)) (.fork (leaf 0x13225c4a889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x12e82c)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xc357f2fc)) (leaf 0x1622bc5382f)) (.fork (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x13c848)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 16 4 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 0 6 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(bitC h 51 0 2 (by decide)),(inc h 30 5 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 13 4 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 27 3 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 5 4 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1da39462865)) (.fork (leaf 0x14622c41803) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd9dac248)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xda19426845)) (.fork (leaf 0x17e2844f897) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xe619431823) (leaf 0x10a60d418)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x2023f47d8bd)) (.fork (leaf 0x16a2744c895) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xf15db256)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xbbd702de)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x12363f272)) (leaf 0x1ee37c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e23bc678af)) (.fork (leaf 0x19e2444788b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xe45c124e)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1da394568a5)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x114e2226a)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1322240c809)) (.fork (leaf 0x1762744d88b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xff5f73ec)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xcad8e240)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13365f27c)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 11 7 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 25 6 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 18 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 3 3 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 32 7 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 14 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 28 6 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 22 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 37 4 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf21d439865) (leaf 0x133e604be))) (.fork (.fork (leaf 0x10ca17) (leaf 0x121812)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17627c4d893) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1005f93f0)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1de33c5786f)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1288a0)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1722dc5a8b3)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x115623444)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x18624c41803) (leaf 0x142854))) (.fork (.fork (leaf 0xd613425843) (leaf 0xdb5af24a)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xa213c2684b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x133836)) (leaf 0x1de344678cb)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023e470881)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x12c828)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0xbd5732e4)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x124e42274)) (leaf 0x1ae34c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 22 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 28 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 12 3 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(prev h 3 6 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 33 3 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d6394718c3)) (.fork (leaf 0x1ee1dc33837) (leaf 0x1408d0))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x123896)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1422741081d)) (.fork (leaf 0x13a2544681d) (leaf 0x1538f6))) (.fork (.fork (leaf 0x10aa13) (leaf 0x105e04406)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1a224446889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xeb5cf252)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xb4561234)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x138840)) (leaf 0x1ea35469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f63ac6586b)) (.fork (leaf 0x19a2744688b) (leaf 0x146685286))) (.fork (.fork (leaf 0xba14426845) (leaf 0xe05b924c)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1da3345688d)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x110e1a268)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x73066)) (.fork (leaf 0x1b22644b889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xfb5ef25c)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xc4d82302)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x12c651278)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 24 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 16 7 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 1 2 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 13 6 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 27 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 21 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 5 7 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 35 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xf21dc39867) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x122894)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x13a2540e815)) (.fork (leaf 0x13a26c4a81d) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1035ff260)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x11018f) (leaf 0x14785e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xe7dc8250)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1f63cc758e3)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x118e2a26c)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de3b47586b)) (.fork (leaf 0x11e23445883) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xdd5b3364)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xea1cc32863)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x2bd))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x10de14426)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x4f01e)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xf75e725a)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xc157b2f4)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x128649276)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 23 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 15 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 29 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 12 7 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(prev h 26 6 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 20 3 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 4 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 34 3 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1f61ec3585b) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb214424809) (leaf 0x124898)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1622b41882d)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xce19431823) (leaf 0x10960b264)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x13a2644a893) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xeedd63aa)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xb8569236)) (leaf 0x10d1a7)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x1398c2)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe2dbe37a)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee35c5b897)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xee1a433827) (leaf 0x11361f26a)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x11620c05803)) (.fork (leaf 0x13e2744d893) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x12f8ae)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xc8589310)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x13065927a)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 25 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 17 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 2 3 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 14 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 28 3 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 6 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 36 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xea1cc32855) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xce595242)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x10f19b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1025fd260)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xe6dc6250)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1be35c678c7)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x11762726c)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x19224444809) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xdc5b1360)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xba16c2a853)) (.fork (leaf 0x13e25c4781f) (leaf 0x2b5))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x10ce12422)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x85)) (.fork (leaf 0x16e27c4c897) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xf4de2258)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xbf57723a)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x126645274)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 8 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 23 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 15 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 29 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 12 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 26 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 19 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 4 3 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 33 6 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e63ac71863)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x107147) (leaf 0xd5da4246)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x7e0dc17827)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x10760740c)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x340580a012223846010) (leaf 0x149862))) (.fork (.fork (leaf 0x10c151) (leaf 0xed5d3254)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xb6565234)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x11ee36270)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19a2b44888d) (leaf 0x148689288))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x12781e)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x17a2d44e895)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x111e1c268)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x2402803004003004)) (.fork (leaf 0x1722844c889) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xfc5f13e0)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xc6d8623e)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x13d84a)) (leaf 0x1be36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 24 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(inc h 17 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 1 6 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 31 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 27 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 21 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 6 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be35c4f85f)) (.fork (leaf 0xee1cc33837) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xca15424845) (leaf 0xd1d9c336)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xba16c0e81b)) (.fork (leaf 0x1422744a81d) (leaf 0x1528f4))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x131832)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16224447889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe95cb252)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xb255d2b8)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x11ae2e26e)) (leaf 0x1e635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f63bc758e3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x145683286))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xdf5b724c)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x2023f44087d)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xea19422825) (leaf 0x1348b8)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x5b036)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xf95eb25a)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xc357f23c)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x12a64d276)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 16 3 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(prev h 0 5 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 30 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(inc h 13 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 20 7 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 5 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 34 7 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1da394628a5)) (.fork (leaf 0x12622c41803) (leaf 0x13e675282))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd95ab248)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x20230440841)) (.fork (leaf 0x14227c4d81f) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xe619431843) (leaf 0x10a60d264)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x110a1f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf0dda256)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xba56d236)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x122e3e272)) (leaf 0x1be35c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e23bc758af)) (.fork (leaf 0x15e2444788b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe3dc037e)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x17a2d4568a5)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x114621440)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x12222408809)) (.fork (leaf 0x1762744d893) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xff5f725e)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xca58d240)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x132e5e27c)) (leaf 0x1c23746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 11 6 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 25 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 18 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 2 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 32 6 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 14 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 28 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 22 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 37 3 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa3746689d)) (.fork (leaf 0xfa1d439865) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xcd593242)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x13a2340e80d)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1308b0)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2023c4748b1)) (.fork (leaf 0x19e27c4788b) (leaf 0x14685c))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xe65c5250)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ba354668c5)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1368bc)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13224444809) (leaf 0x14167b284))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xdbdb035e)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xbe16c2784b)) (.fork (leaf 0x13e26c4781f) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x10c611266)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x20238460881)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14b866))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf3de0258)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x11d80a)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x125643484)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 8 3 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 15 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 12 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 26 3 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 19 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 33 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021e43a869) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0xd4da2246)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xda19416825)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x106e06262)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1a228448889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x12a8a4)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xb5563234)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x11de34270)) (leaf 0x1ea3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e23b4758e5)) (.fork (leaf 0x15a2744888d) (leaf 0x144858))) (.fork (.fork (leaf 0xda17426845) (leaf 0xe0dba24c)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1be33c4f88f)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11161b268)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x2102202402803004)) (.fork (leaf 0x1722644a889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xfbdf025c)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x11f88e)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12d653278)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 24 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 1 4 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 31 3 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 13 7 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 27 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 21 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 35 6 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be35c6785f)) (.fork (leaf 0xfe1dc39867) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xd159b244)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x13e25c0f817)) (.fork (leaf 0x13a26c4681d) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x103e00260)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x12223c46889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x129822)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xb155b2b4)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x1378be)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1f63b47586b)) (.fork (leaf 0x19623445883) (leaf 0x1438d6))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x12689c)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023c440871)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x63e))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x10e615428)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x5702e)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14c868))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xf85e925a)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x11e88c)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x12964b276)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 9 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 23 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(prev h 0 3 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(finish h)⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 26 7 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 20 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 34 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d239452865)) (.fork (leaf 0x1021fc3785f) (leaf 0x1418d2))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd85a9248)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xee1cc1b833)) (.fork (leaf 0x14227c4d88f) (leaf 0x15687c))) (.fork (.fork (leaf 0xd619431843) (leaf 0x109e0c264)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x16a2744a893) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xe615429813) (leaf 0x12b8a6)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xb956b236)) (leaf 0x1111a7)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x121e3c272)) (leaf 0x1be3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1da394668ad)) (.fork (leaf 0x10f18d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe35bf37c)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x17e2ec4f89b)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x113e2043e)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x14620c11803)) (.fork (leaf 0x17627c4e89b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xfedf625e)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x120890)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13165b27a)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 11 4 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 25 5 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 2 5 (by decide))⟩,(bitC h 18 1 2 (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 32 4 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 14 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 28 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 22 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 36 7 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfa1d432855) (leaf 0x13666527e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xcf597242)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x420740c815)) (.fork (leaf 0x1ba2844e89b) (leaf 0x1518f2))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x102dfe260)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x19e2bc4780f) (leaf 0x15069928c))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xe75c7250)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1de3ac678cb)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x117e2826c)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1d239454869)) (.fork (leaf 0x19226444809) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xdcdb2362)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xf61cc2d853)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x2b9))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x10d613424)) (leaf 0x1be33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x87)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf5de4258)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xc05792f0)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x13b846)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 8 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 23 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 15 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 29 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 12 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 26 5 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 19 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(prev h 4 5 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d239471865)) (.fork (leaf 0xf61cc3585b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd65a5348)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xee19c1b827)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1328b4)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16626c49883) (leaf 0x159eac292))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xee5d5254)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x11b806)) (leaf 0x34c3985b0ae15029c43026)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x11fe38270)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1da3ac728cd)) (.fork (leaf 0x15a2744680d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe25bd24e)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea3545a895)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x13583a)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b22e44c889) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xfcdf23e2)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81a01c) (leaf 0xc758730c)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xee1cc29833) (leaf 0x12f65727a)) (leaf 0x1f636c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 17 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 83 [84, 87, 91, 67, 115, 19] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 31 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 14 3 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 21 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 32, 26, 14, 62, 94] (by decide)),(prev h 6 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(inc h 36 3 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xd2d9e33a)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1422744681d) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x10815f) (leaf 0x105603262)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14224446889) (leaf 0x148860))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xea5cd252)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xb355f2bc)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x11be3026e)) (leaf 0x1ea3746a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f63ac718cb)) (.fork (leaf 0x19a2444688b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xdfdb824c)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x17a2b44e88d)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x110619268)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x6a054)) (.fork (leaf 0x1422644b889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x12e8ac)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xc3d802fe)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0x108a0f) (leaf 0x13c8c8)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 24 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 16 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 0 7 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 30 6 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 13 5 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 27 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 5 5 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(pinD h 35 1 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1da39452865)) (.fork (leaf 0x18622c41803) (leaf 0x13f677282))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x12581a)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xea1942a845)) (.fork (leaf 0x17e2844f88f) (leaf 0x15787e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x10ae0e264)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1aa2744c895) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xf1ddc256)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0xbc5712e0)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x13a844)) (leaf 0x1be35c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x15e27c4888f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xe45c1380)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ea3945a8a5)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x114e22442)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x15222414809)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xffdf825e)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xcb58f240)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13365f4bc)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 25 7 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 18 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(prev h 3 4 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 14 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 28 6 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 22 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 37 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x34642088d1a889f1d9c4b48764889b34a41158d2a88971c140f0419b8336235a224c13f02ba07ea223c76d0ede23c2222c363127e0d92221cb5903c62d6a220c75f131a1d7221fc8b511b90fb61f688de8107020c46d84db11c110ee46a86b5087510f61fc88e48877235423688750ba110de381876480fb01f426388de84970d7c1b38067071207ca121c24b048510b60998376832b065446b44278d16107a210c6b70d7a23c220fc7710ed607ea20ec52d11a1105619f83f388360fd21f8c41f1156236a1f5c7d307d50fbe17e82e287db06343d783eb8fae07ea1f4c53111a10f9646b88530bd9090e12181de87c7236c20d83e18102074a1efc41b083a19d21eec0eb01da07ca1ccc8a3112e0ff21cbc78f0f2607820c6c8df0f5606343d7429d91a20c1414bc079017101de14b829d03e500c610288d300ea01dc0f980270062039a1bccd471aad0ad615a8bbc86af0ad45dd4355856a2ee21a9c2b5176d0d3615a8bb4846308c4567434984622b321a3c23115950cae1188ac8865308c45634137826e2b02193c137157d0c9609b8abc864704dc55d4321826e2ae211ac23515450c7e11a8aa0863b08d454f4315846a2a72188c23515350c360058a9286170a6c51d4303853628e216fc29b146d0b7614d8a3485b709fc50c428d851a282216cc28d140d0a3e14789fa85470a3c4fc423793d60a8c11b89dc85af0a8c4ec42d5919e16c2169c8cf09210afe4658472857b0bd417142bb91ae17cc4b485f0857317dc2cc85d6856f038446942b5976200045d942b3954a168455342b18cfa19fc340868303f61e243c588f08323064446b42af80f201d2149c271005a09e2142c8d50bae257c2ea42819422284c11fc4c511b108d654b8207153104de55a8ab7026b04d42d688db026e238a09ac8d7026a238a119caa512522a9a118cac304222b12117c50111b9034e5418a8114aa248c52b400b801629f4536400b855e034c14d8a3d053228bc1498a1f051a283c1198231046a08fc140822f001635546a9899e8017002c4d6422f845e26ea140c281138908fe11f89d2846b08d44f14231846227ca119c2851401034e14d829904fe0a341478a5114a628fc5208a3b145628b45108a1b141227ec06982370466276c4ee89d7139604044e440d393d6279406988d2855f0a6c14c827f14ce29a452a8a57055a293451d8a2d143228444898a12855b295c52a8a3f123a2902151c2a3138e07f44e442a38466272a14dca31041628ca14cc27f0526287213fc299053609fc11b823313da27bc4f389db13ba275c4e580ff13910a6e14789fc85330a34505429385260a3c14289fe85270a34506428f93ea000c4fb428d940608145024285846209fc4f84231846a08c44f04235847e08d44e8423f850208fc4e1428185020a146a98d5113390a1600589aa850308bc4dc427f846208dc4ef4231846a08c44e74235847e08d44e0423f847e09fc6a88d4f133509fe00589a8847f08bc4db4237846208cc4e64231846a08c44df4235846a08dc6a78d4d133108de00589a6846b08bc4da4233846226f411982351a9635244ca42358016268a119c22f136108c611882331a9a352c4cb423380162692118c9b3045f23344d7400b91922682004c00912ba002a116c00912b6002a115c00912b2002a114c00912ae002a113c00912a2002a003c0091276002a002c0051202001a108c00511fe001a105c00511fa001a001c00511f6001a000c00111f2000a103c00111ee000a102c00111ea000a0fec00111e6000a0fdc8cf119623b20f9c8cd119223aa0f0c8cb119e23a20efc8c9119a239a0eec00b118e00220ecc00b118a00220e8c00b118600220e6c00b118200220e2c8bd00150706444800a837f221400541b58e2e001a0d8c715000d0636389800683171c4400341898e1e001a0c1c70b000d05f636e800a82ef172c003416d8b8e001a0b1c5c5000d05762e1800682b7170400341498b7a001a0a3c5bb000d05162c480028287161c001414189de001a09fc4eb000d04f6273800682771394003413989c6001a093c4df000d04962578002824712b400141218952001a08fc4a7000d045e2528006822b128c00341118942001a087c49f000d043624e80068217126c00341098932001a083c497000d041622c80028207115c001410188aa000a07fc4530005036e003845100090366003844f0009035e003844d00090356003844b0009034600384490009032e00384470009031e0018443000102be0018441000102ae001843f000102a6001843d0001029e001843b0001024621b8008811f109c004408d87ca0022045c3e30011022611b8004810f08d4002408584660012039c20b000101c6103800880df0814004406d82920012034c1470009019e0a1800480cb04fc0024063827a0012030c13b0009017e088800080bb043c000405b8122001202cc08f0009015e045800480a302240024049810e0012023c0710001010e0378000808301b4000403780d20012018c067000900b6031800480530184002402780be0012012c05b0009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x168c46c446f88de00f446844ed99120bfc64340bb902e238205cc8d1007602ec05c826f121e1312253c7d50fa2129c1f54113840e055c09681128667081c19981190225111646a85fb09d901d61028093010201d2198c38b08890836000821506620832027c04b11ae013c44085ea85730ae446a4415882a23921fcc8d90c9e25bc326414b84220e2c094819f0236052a072c8e507f1038607080e48b1f17b446b458d8be6235a1fec3fd11c90fd61fa88e487ff0ffc472437786ee238a2c5c67711b5162633988da8b0f192c46c45858c9223622c1c64f11b115ee33a88da8aef001c37145758be2235a2b9c5d911a90b1616288de8ae3000437642298452222a115c22b115d10d6002871c845b08b421a40bd817a2342294c52911a1149e29388d08a5714ac46844f1841613c22b7c7b111bd15b63e388e08ad71f3c47045698f5a237a16ac13505a9159e000820c8acb1ebc46f4227844e207a2b1c20702250b1e16388de8ac3081403a40c1818223422afc0b911a1157605d88d0817f02fc468402b83fa00aa0cbc19711ad0e061c088e286ff0dfc47143e784520f9a0c9c19311ad05e60bc88d482e705cc46a406b800601aa0b7c16f11a905d60ba88d48ab704d446785ae8ab3081c2c741d783ae236a0eac1d511b50826003820883b7076c46d45578bae23522aac5d111a9154e3e588e08aa31f1447044b19126239221cc64711b1037e06f88d281bb037446943f787ee239218ec20509610b7e35388dc8013002421c428f863a0b7c5458a8d15062a04069855105be2a2c0698a8d14da29c452d828f147e08bc520455191a203cc5358a7114b60a3c51f809f14810b7e16f8a6c893b319c24e8c6882e305c446a454f814602840ef454d91a21abc261841c8a972c142ff8b0686730ce40ef40e381c6234a22dc1fd0e46122422d451b8a3627a216fc2df14e910362068d1e8a93103468e428185022852041c0831449151e46f86fd10021eaa2a2c8d90982150e46c86810c950a7e610829f184515065ac868516b514fe46c867f0b32193a29ecc670fb231a229dc60d036e07ec29cc00503e514de5cb8201172914d65b38b6916b22d6c5a68939168914c66108773184514be33888da8a5b0b8448d82ea816f234405c8919016d0f461e888e28a4304cc1bf451f84f2241413a451d91b6076c0e9837f00a212b202ac05511a506660cc88d688eb080436488d711a60f5c0298190826304c409788db07e71b2446b437b85ce2514170430d8faa1f4447843038f220b6e1f988e4855b08641c4836285372344060890501790a6610e840b06bd09fe1e98151076108d645c84748403237446982010da6235a119c2cf0fb2237a118c37b11c504de0fe845a818b2364327897f0c9502962cb8646801708cc28e8231026e0a34559823506060b6c005827f05320a6c5498a95055a03145208a3f15062a045088a13014a143446840c5943228b41868a3f1502288406288d2861b28ec5148a39149e298c5368a7885b70b6c524830d01a6297a181c30d01a60c0c5318a7b00162a5228ecad115b508ce5778aed0a3a2b741198ade8a3b0a34557832706920c7e5688ad8851b0c7c28e82df14f60a341818a648a3b2a4416f8a7514d90b7e1468a6114be0ab4147c23714890a3611b82db149508de16f851d0a3e0a34147851b046d147e1408a168a3b020c513451b91a6279402a89e68a2b2e8c0038ba48a272f740028bde8a0f2fac1248bec8633234c64983191929114667883c119e510362288d1b081a3462228c45111c9141669b822d1a710c2e69f80091a810c0e16d8a4f0616020c14c8a2a85b70c0c282828105b514160418a288503284446c8a13050201f4468450391c22f3c3838bd083a7074c46d44f98b3e191a041ca210106288a27bca81150616042be81fa89eb306c6168c2f1842308c60a8949181913ce230852889df07ec10581f289db119c2ec44eb8ffa1fdc47844e9881a22341ff44e78d0219fc20f44e38002090427144df8eea137a272c87910d62192271c2150419138632688d889bf1dec0fd44dd90e2219226dc2fd09ad1366390886f10c9135e396873105c50e3e66b838f19b1134e46b85ed099204840fd44d1898e1a3422344cd8f52237a265c64511b106e60dc88ee8993235c25281470bd9131e3488695083d131615282a103e50fee1fd88e4896b208c41281e08967174c46a408784f20a4c1b3835f010e019c0f944af8d5e1ab435988d111aa00ec05d448f8e561cbc0f04055891e015446b44ad87120e2c0f9437d91be1ebc4c487b080c3238c030806d06f912ae3d588de89531f943f481fa894f181c478444582361112252c5eb11ad128e1c5811b06c512861c5811b06c9127e1c0892d06f5114668c8d1b08a2226446f449d8fc61f7c0fd449b8f92238224ccb0b1641039607288d2892f1a9c46e44918f66237a22cc32f08b112363e789730f9904fe468813f027a149a0cdc8d7033624b40ca448b9a0a08a468340e791a607e4073448781ce234a242c6b511b912060fd86f90f650386469891501c1020e04188d288ff30fc628447b993e089c650445f9a4a117a23cc33f07e911ce33c88da88d70cd41fb444d889a34ba22fc44d1a59116620583fe88af235435a815b91aa174c0ad85d088ab17e42fe88f088a7335c1c68cd888a3)) (q (ReplayFast.packedGroup 6 0x34c140475186f200f404147499802305230acb050c2a2c1a3a3cb05034e2c1a3a2c11709651d0e378873f8ee21b4a118c8e3046225041bf473b863e0c2a39bcb050c1a2c1a39acb2f166d15d646b88db0b5215d40b684728e67235c46d85a90b1605b42ba4689897612240f044a996b21a245ad414198ce12a4634413d828204f42b2473187720f9a394c6f30ae10f661ec88d684a3094412681de8e4b010c0ef471d8ec2262c3b1471b8b2a078238ccb050c0a2c1a38bc04503251c564718cc908a6185c6678cdd0dbd1bd637a88e08e272efc10f8bc08dbb0e1c36e47118dfa210a385cb590d262d6a258c9930961071633e870a82fb05f40e288f08e1f01f4261855e82c7058c270470d896a1362385c68311e11c2662f8c708e0331c463f44d381aa032c08684d28dff0c4c46941b591c21c0c2b581b50ecd1bd635583eb0aa5022e04588ee8de3107c0fd86ed8e061d9a355c8e112e6133c35546eb85f20b8a374c5550222155a373ccbf0dcb333c66e46e3862614b2119c23303e51b8667d83d919f91b7e2dc847b089a16ec18f845f06151b761c288ee8db71a040fd46d98d0213c235ec6bd11c51b5e173894705c51b5659b8b4c8da71b3c4c586d1890622043b146cf890622043b046cb89760c72363c59908711af61c283c906fd1ac634084cf0af51aae47083eb03f61c0c2b546a7896e0c7234ac8db0b5219fc2c5448191be0fb41f584c109011a461f581fb0df215ba13fc3b504fd1a3646f86fd114212aa345c8d10ffe11b446884c30d7614a2208c8a30822237a33cc439027a138233bc7810efa23c22a3c8df1142151a04ec6ad092d026e04d809d03bd19d61db803b04e119ce09b81e08ce306f40dd863a833f067c152417991aa05cc49381788cdb118c09b415382a6077a0c1c75d0ec2060c2694345905623941a288e284e709cc49e82768cd716742c2433991be13042c381410ac908fe11f88d0866f0cdc19c445988b2239214ec6b30d5e234404d829c8cd306f40dd81de825b04b42b1466586860d040ef464f82de24c40b8464d833e068c0f9464b843a0efc1384649867a19162058400893f127c471464391aa00e40d181748c77094c12a81de8c731c142b8463791a20304488855c8c3f01ec05e4347995e322c1a345b798d631ea2dacc4718b916c66238c588b5f309461c45ad85ae30422d3cbfd182114565fe8c168a0f145428345a596be2dd22d1cb5f16f514ee2288b488a6f2ccc5a4451396662d3a194c32916410c461888afc8a0b2b8c57e450386222bda277cae315ed0d3618a8537184d0c5616b851318250b5e27782d7062a0d345e344ef8a062ffa16bc4ef05ae16d45c644ef892616c45bb4493891616bc5b0448b88a216b45a5445188a2169c59a44518652169459143298642168c586432186220ca457c42af840a0aba188c32106222b92152c2a50ef21e0c15084ee884b18140d7853a873b22b42db42039176124a0f8c20303e10c9e212839c846f08dc1934281846e29c4140850515110c8611b8321091629ca206c451081916f622885bc8b7316e42de461b99aa338a30cccd319c5185e6698ce08c0f32d466245ff996a330a2f9cc8306a917c66328c768bdf318c63b45ed98ca31d22f5cc6318e9177e61f8c528bb3310462845d7983a30c22eacc1f1861174e60e8c328ba3307c61945cd8656302215acb810569172e5c182b48b932d5c5b545c796aa2daa2e2cb5716d9170e5948b3e8b832cac5a0400b80162c621a4c00b162d0c9e5388320846f0c9c11b8a46864f290c52e430b9a620c2a18fcd311a690a361468b0085470a3457f400b851a002c581428f85462b9a146c5c1063e0d24193828f051a2ac22e0c2a315d516fe1518ae8861734cc185444d9a4e1132206cd17081916f668a840c8a93344c2a445bb9a221522228ccef08a116e667684508a3733ac28d447b99d2146a1abcce706ad0d56648835486a7323c1a94319991a11ec18c8c9888f711ec6524537981e144e2818bfa86572f34195432597960c92191cbc90645141e5e283148a070d3428385131786140c5e945138a262f82283c50717dd0ad65c982b485bb2e4416e42d9971e0b6228acb8b05ad0d362da834d0a2a2e2429b8b988a2b14545d345b596e616c65ae85af968e16b659885a7963e169658485a395ea0ca61888ae086432a1c14043118a0a168c194832115522a1418845a395a22b4a282ca6f0917290c52c408393ae020a1bcc9d501050c2e1bc830b0a0a34f2185c30b1a890de61bc848b0a0a34ea245c30b1a8511462458d0308a233e2245c48b1a19146e28d8d0108a233da28dc48b1a150d5e1ab8cff08a233d21abc48b1a110d561aa831919390d5623d8ca886a70d4c18c8c9a86a711ec6534347868e0c6464b434788f6328a195c32b068e140c5ed43478a262fa2195c50717ed0c96192832b0a062f62195c51317cd0c962838bf486470c8c192850317ad0c962898be48647141c5f94315862a0c8c2818bd48647144c5f143158a0e2fc215ac2b5062a14dc5d043158a2a2eba16ec35705ba14dc5cf42dd8a2a2eb216cc35505b214dc5ce42d98a2a2eaa16bc35305ae14dc5cd42d78a2a2ea2151c2a3068e0a3c556832485472b4456b428185020cac191831515550a065688ad481070b74041828105b20a8c16b851a8b27) (q (ReplayFast.packedGroup 6 0x22e662f8ccf115f31c444a8832915b2b7c28288d5161e2c443a388ab95e213ba454c2ff0ac9171611d85c491271514441c15d03f5181e46a84670c0d20f646a85f70b36155a383c70711c1204601f81368fef1bec1bc460782161fda2ffc48f1079172617d88ee8b8b0bd41754593913608aa295c5c90b8a2d645ad8b51168a24e45a1413b8a5604ec294419f914223620bac59f11aa164c2ce819f02e9147628e88e289db13b4303435586aa181a191c3550bfd0b6616c832285470a8c5894713851a2c52303c8110c0d0cae4088cc0864b0c94389832b18151b061928c068d7f0c94602435399020d4a211c8e11156108c46d43d991060f620f6c6bf11b21b040f688d08d7f235435f88d890bb12d444943b9802a0ee2063c0c710b90ce619c88d88b07160c46c46b38d5e1aca3d8c7b111b1228e04e88dc8a43238c20d852084270d04109461b8ef213143c1861a8723119422d438f99ae33641c783908ffb1ff446f47698ed2141628385048c3f187c46848998b2a10e2246c48d11c1225663f8352912707842d5862311150ee633287a8870b0ee41c283668c4f189c472488d8912060a313c791112e189c258488b8b2e1562444c117021216322c1c5910cfe160a443c36106ce04741e0855486770cec19e81de8c931914324833b03bd214e46c885308710bb622e8136845f0c4c176409f813e08bc468488589da17fa43ecbf9180121ce190881709321d1c57842d185a2238429e88de902b31b418cc81518fa0c620dac5fb036921b6319863103c10b4663382d118d103de5418a8101ee234a380cc5f0e020d4a435c45311c5217625a86f70ae116de610894918450d1e2db83468b13203c376457d81e615f4468457b8af626042c444118822236242ac8e3071604ac11846a78c4a135435340bd817a2342429c9830995214604281f2909f236c5a18541109b2d345b147e591aa11b43f246e790221b9a3ccc8d90d7614fa3cbc7970f320782423c13108e9084e10982390f5114d65b4853516862d3241ec4890d0f118409b44a98d0e12a40fd4391872223ba2d0cb59100a2d6a08ec11d0b422352049c093012a077a41dcc7119ba31fc66783531067204465f482b897e07ea414c8e3079e0dfa1c9c39311c5037e06e891901bd08fe35784c30a5101f603e823e904f0f3c46b41d791b6076c48a81d68333235c0cb890b0331207e4228434903b07e40c846b391a21ab435988d5006a1572403c8d5023a05d23fdc6ad0d6605ca3a8c11b07160da238ac2b7009203722afcc0d185230ac2988bf90b4d015e2af80570ab906de5828b07035e06dc0f9406582e201940b946e181de03c447746df811207ca36cc8d50b3e21c42aa446b91ca102c235461b842207ea280c09711a208bc16f409985be140404c88d08a071b640fd44918ff6201c478437991be12442b4432986f2186a159c2b315e223443a88a570a06235c24c87c906510a3e1598af311ae235456f8747051e2bec58745f386f21c522dfc3790dbd13b627685f2868f1b84276834686af0de41ab431989da0c62283c2b30b7d0b5e389850681070acc389808305ae305a191c71306450c9638983248b9b1c4c2e642a385660a8a40dc2b3051d0c4604182b306210a36159828c862b0acc3898083062916b604182b30e2616b229dc2b3010614ea245c2b30106122a1a6c08305661c4c1a68c389033020c15985028927020c159849316e9205e159808306510c8615980830641034e159808301a51146159808308a22d3a2e1c00b0b85170600585c08b730de42dc440d86f210322dec3790b79146e1bc851a88f70de423d46078dc2181a2ffc6e10bfd0d4e276835286ab13b46428354902b1b8465848118dc232ca406c4fb09fa0782404c8d101da00d406047f58a6a2cb459b444591aa111423385fb0fe9201634b869303f5200e46c86210d02031205ec0bf120602f23fec569130e15923fbc8d50ae61fd64be84b28fdf30841528c2280fb01f446c47eb8482091c0ef47e991ae220426986d0824f23843eb81270aa51f9e46a84610fcb1aec2aa472381060acc19084990652152c579471f8e3e1c8c0f047db8862239445a88dc8fb31c8443247cd8d5a23621a4c0bb101e0b82005c2b306921f6457887cf0f9a002a3ecc2a300151f3e3a38adc8dc332ac1a28cac85672a9455386e105662362370c11d11a90de64718cfd0dc21eb2041c7cf010611bc1bc47cf91aa0de401f80828f9b0a3c14646918d22237a3e5c3cd07611f262a58ade8f8f1d8c264841e8f8b2a0c0798a808247048c08081e08d631ac446d47b9914e22ac1ff47b785820b0c05e402f805e00aa258c8e5114e12c23d9c8df043e130c255449192da12423d8c7ab12d619aa3d7c3cf07611eb644088d68cd7236433f866a8f57236433f859d09c1057621c815d0b0d1b1e46c86bb0d8d1ea61128566860f0c1c40288de8f3700cc015479581120b440f9456b823e045429342bb91ae17dc2d482ba8803106c20041b58bee07ea09cc551036a15ac09c81fa8f1712b41b1461b99a2186c36f8cdd19be114c6638cca8ef71bbc2b8476d9996336a3b5cb05035a2c1a343cb590d0e2d6a3b4cb0f16221d662a58af309dd1d5646c8681098208da35bc8d90d6e19f41fc440f881e08b2140cc4918b631b211bc8d90b0a25ec2c340d3846e) (ReplayFast.packedGroup 6 0x7be01b806f054e07bc0f882aa919b0e9c0d2841511c522ee1d483a507420e9c1d587cb11c5040e0378170818f0314466402b91c2031c08188e1018e218c01587ff11760e941d083a907560e9c3e588e29177236435784c312ea25da081c8bb11c6236c47284d111b2188426186af0e421ffc1d283a107520e9c33683cf11ae1cfc36481030aea2334340897d0d2122ee4718953186a238446d88d909a230345fc83a9121e141c14685c1168615042e38b27165a2cec5a88b670b961734310853d18aa0e941d083a70cda0f3c46b8af10d922bec2ba88bb164a2cdc4278b7f05ba1afc60c85d1020632dc25187ef185a30f42ef85eb116e31e4442895b186a31e465b8453181a343c472874f0816310c6268c5f199231c430b88951066333c66e85bd089a1cec22f85bb0a36336c6658cbb063231b462d8c49187630a460a8c0105b22dbc5bc497d88161d3a2b5c56b07d607ec0c5856e8e9f0d9c1b583fe8e9b120c3a6874f07d61232081c8d90c42130c35788a1018a10e433e86830b2e2034353885d091e040c45988b10cee253a268c3a507420ea41d583a70f96238a213c4d1084e111a4bdc46911f61c724bbc8e5074e11ac4bb88e292f323941ff893707ed25de47283a5074e0f3c20d88d707fe1cfc208896c92eb0e941d083a907560e9c3148911101a118c22d88d70f5e238a4b8c8d306260b824b6c15d07d91b462b586d092d70634408402b91c2031c431802b11c5247e171879b923e0baa143c18d089100ae1d388e508d60ea41a683a507420eac33683cd079e106c16d88d907fe06940dd81bd116e1abc261841102ba234c0158707041a077c2a7879b05c60154183871d0ad60fb2015c8d909861abc21c811d0b0e057446b866d0056165c40686af0fee21042248379060e0fac14382788057128c1b1836d041a077c2a7802a92d3078c0ea49679126228446686db8cfe1b6a47ec1190ac5031e1d283a107520eac1d380c70f5e238a47cc1090ec523362c383f908222332409c10711f51b1601988f8818f238c39588e10e0a2364357896711ae0ea41d3866d079a234c06388db0d921fa42ba850107d612341a44289823a10e2063c72b0e0a234c1d283a10156031c2518967000223941d483ab074e19b420a88d9037606f435784c303be153c01586f310c215c2015c8d911ae00cc3cd827500aa23f4144802b10260574264889d113e1b1433b496791c606941d3841511b6188446c49658a9e0b82143c2870f061b42015c2a511fa153c015410383c2203424481030ce5258e1b1808b011f0d7c0478362869b0bf433a431592a630d449083150b5e25741a6496196ca2cbc29b45a38b460b624afc3bf04dd25762db8c0c92b7238c69084231a4517064a98b270b8125665a985348dff234c2568715061e0c5c36e4177813e1bfc170416382ee058a38dc68503ce236a224c63f0a9a14a4087844888c3118438d4811887211242c3410388c6040c07f8811077e09d2096c1190259255e46f86f91231254e58d81a516391fd646d8b4516a21fd24a8c8e508160fda4a7c0a90912248a48bc8df0a5a0bac46882ff122d244e472891307e9253617e892892970dec17186d70176092422749499066333a4a3c87510c9054e0aa8152928b169c4a1c5a505ad24fe10e893e928311bc01f88d4927f102c1b3493b9242152c46a81b701ee21ca49ccb5903ca2d6a49ac1e7165a2d6c59b884c925f234403d8305017924ae189809705c924a6189809705d1249649088d314da1f141904923891e1c72487c90f124328fc04f8a40923b2ce45a688ce834b069446e491b8d7e306248cc8df0ffe245e26184cc88d7102c19a846b126e0ffa48ac2f9012e0b9a489c95307f52446314862b03c1243e0698a6c8b930bc42e4490d823a214a262cc21098a308a485cc2d09ea308461188e718021de42d0890785b22d8c5bc49059842186c6114903863232ea480c32f05310a2602a82890eb9220e2a1888291ff04641af48fd80aa01343b14059858a016416342d98e260b6216bc71305ad0b7638982dc8b971c4c2e542b58e260ad218ac713062916b638985ac869b1c4c1a648fb8b0e10e429381090891135e17a84d691f3028c025802a91ef102411648f591a200d431b438382660e0a373c46d11a917666008c1b09ea174461e85d9189a17ac62f888518e2185c44a86e70b7d23ce2ca880691db2094445473596ce14d42a0873491d7236427383f88e67201446c457591b615d44b9873291d3236c364886d03c216ac239461d960a187458347d391c21c0c3e9848c91cf30843c18c22919f2d945968536813b188446e86c912f20272466c35f023b047446c48cb81aa036434848c9890617ec2c7482b9056237a031c0630701019e0338366905720ac1f647f791be1f4c3fb42af8cda0aba463c4d30da5231647183d7055d230e45a88dc918323442bf84690a4d1c4e5c381ed17090a36389828d117e2bea146c28d162522fe5828b0715e624d4578466d87b2238a317c4fd0cd90a5e46881df01360a5a2b3c2210acd11e6310862d0c5e236c472841b085e11e225cc8d50d5a1b62216c707044a1d72157c8e3083610b2049c093055d069631788d8834306940d088ee863b12e418e456d91e21a0c44e85868aa323842a889910ad922f617a821d052522ee587854b1159)))) (q (q (ReplayFast.packedGroup 6 0x40c5968b3b0a561da405a8b3712b2172c63c8d0f11b62d14235891d0a6e2dbc6218b7f16f20b7416c83250d8230642e8839b0b5e0b5c2d28b590e16110c38d869700d21ffc390873f0d21023e01588d506c6027c1d386c711ca121446e83a911c2238c1e68125079e235c27d88d909860e941d085d9011e188436488530b2a203424787450e0a1fa4449408f874a1b1c01588d506c6027c1d388e5090a23741d484ff11a6238447183cd024a25441d088d90bb2114c65b8a6d01a62b741e78af109de235c2a581f107960f1c40d828d0b82040c5968b3b0a561da405a8b3712b2172c2618d0f11b62d1420d891d0a6e0ff45bf840705ba0c940478c43181a238427f8c7909f613f446c869f0c5224445b7848f0e0a2de43f482d90d82332460c85d1073616bc16b85a50e1621642d0408f818e0a241b7835103ae078c047485987d61bbc1bc446b91ca11aa27cc8d9114213e241ecb590e362d6a092c8d9098622842cf81250871163e2c785268e8b1f4c1a446c7916a237208bc1170a4d0ce646c86bb0d8e0ce40fd45af91c2315429e85ae86c70d8c353c8b511b919de6108677184518ce2d585588bff253c0f0415b91aa11b443a815a88972354438883c875702ec37a4363805623541d586b511b90a261b3836308220a221d5c95307560c1c1d483a711a6247a1d5c8e30056235446c84c311f2236c4b183ab11ae238442c81a511ca0e941d083a70cda0f343a78411081610e42ca85ff0c6625b4353844b0e8923e601583ab11ae23841d28859034a254c47283a9074e24dc42b88d311b2235415c893b07d6236426183ff123e104449088a90872165431943ab874a0e841d483ab074e1ebc47145ff814e17fa42cc97511c51d1646a84670e8a14cc42c811f11f125d646c84c311ca00ac46a83a507420e9c4ba89630bb2214c08e836306d60fd24bac3a711b610522fbc8d50bee16642b946338f2617fc1cb431d8c660c723a2c8d508ce1d142994971916e23724b1c8d91142256e2cf885292a722dc46e493b91aa17ec23384b292430b044bc473b8bd6221220ecaf10e76235a087c10f083923ee26180a591420292466c4ab0dee203245dc8d709a61b3a281c7d30d560fac281488989fa20341cb877690e70c1c3f982e2904f16ac476431d89aa0c7239dc2ab0e752066244885c902f13fc4b84125824a13f431484b51222123c3bb4807860e1fcc17246398dee208c31c47778dee18e2019c4c3006516be2f585af110a185a2a4c71b03e5103645a88dc82f710342a4817a8e7707c43e4847e8b5f303460184f5182a02cc2af8c4d0b5d18363fb882a8c0b181430681fa85db11f417681e08b5f317c0b88c71189216ba391cb5916c5163e08481170b1d1c4e10581fa811f023c4b185c9061e0b92346c89711b104f60c6813d03f50c9e193844c8453182c11445f38212149a2efc6810cfe1a422ecc41107320dac1b345c38ef207ea015c02b11b916fe472840308260ffa2ddc6810cfe07143bb81fa82f7062c0bd873a8b5f316c44a8c6d10660c646678cbb19ba332c2de8cdb0316146c39d85ad8b7605ea29dc403080e23ba268c41111420d7a015c8b5005512664a9893a892730d44ad85d88917256c19585f288ff254c49088728653256c19442b39242254c159447192a62484391445f92b617ca228c95b0b7d113661a85ae8107254c490871301050fce61a85de873730d423f431192420c42193c92112a616b2190c92112a614ea178c92112a6122a155c92110310aa6490895309250a9e4908953102d09d6490832081a7248406941f192a612620f7c953124211420d8c9530b85002e4a9800b16522d020c5c95b089905ee4ad845e82e330d461d410392a62c9a05ac953164902ce61a8c3c80df01fc0ea4069879612b42e48292807f118c22d402b80560f1c47140338ffe1a32015c02b074a0e841d483a70cda23843c6803311b6134446c86af09861884063867f0d0200fc39080b3013e0b8405d86f10e7e209c471403f874e0e841d2802b11c200cc46d878f09a2236435784c30c42031c340867f0f1a26441d483ab069a234c48f830705ea0bec1788069013e203417080bb012200fc20888a10e9e238a01fc8d90d5e0e941d083a907560e9c3368853099a04742cb814312c607c408188d7007e1b24293888903f61c0c0c588630ecd01a61a688d90c42031c340867f13221534294810f128207ec13a8069082222843a788e280d31de4002894105e20bd442984cd023a173c42081b1011e201c0b8836300d200dc03782a70b920aa41e58327073502ce47182df079e0fca019c02b11c21e3c3c9878d132223941d283a107520eac1d3866d08d625e420884070806236435784c311762334063815d087200cc3ff89570e42234c48f80b5013e20341708091061e23bc08180b308e204fc47d88f2816b1ffc08e86af089214b405a80b305e602440bd81710342165423688d708b60782019c3a7074a239401589790822236426186af119a10e408e83a1018e238445d8403080e11ac3c689910f1e0ea41d5834d11a6247c18382f1099a21041b181ef013e2034170820701221724081803311c6239416d836d037a0aaa0f7c11d11b211242948005031625042e78275100e07bc0b848f3883e1c72155c20d03bd040e2ca811d020623ca0f8c7af11c5) (q (ReplayFast.packedGroup 6 0x134e24184d3094a16ac4914893981a2fe439686bf183217441cd85eb110a0b6460084f5182a0a8c62f8c71112a20cc1948cbb063231b462d8c490d3e05c46108c2311ce169c3bc82a10952224a141c23b0b8a0bd414141af97f22b7c46a844d035e26223b4cc19185a02cc2f58768934b025c17149a391b218a405249358d3e05c447385a70b42250a1a9c35306a91da660a82a30d3e317c3c1454798e21da2276c89518da13b428fc31909150b0e46c8b2d0a82147a060c0c10aba18dc03e85468583234416082c3080a1b8405e48cf98c231c20d9cb0503662c1a41dc2f112850db61b682888e37236c36281df01e306f431e406f8e3601bc46d40ef81d603bc07680f0900f25bc2b746c783d21b72329c41106f118f646d81f907c517365a288db107624d446745cb8ca6194218ec4fb06390bb63638b0485d30bfc4038283850609e216bcc5f05ad0a1e46f863d050d029e27e80a705d9024e3f982e88027004c00a8092864b172c19242b5856a0c921f9c5cb0b990c7e15a85cc8317062c18f40b381660fca4c0c0b3189d0a8e0598c4c82070a8c081428d851a040a16ecb7f05b902d658880b482e7101c0b945038a06238219cc18d067115ae2b588de889318f42244887924e221a464c8c911c9202640488e4902f027c40b48018fe202ec40087ff05ce234404b88d292c3258446e47778f1e1dda0bbc4ff02ed253e053894e9197036c46543b980220ee2214c32d02a20ed43d7412d867a04b2116c4290459209e3118826806700cc46f409d813a237216bcc711892225462d883318da260201ac03501da068c022806a82f705ec16b49a185f2151a4cfc7eb07dd09f613e82830a591e2617c86d68ac3025c4694227901623c208dc08100fa158205cc789044d015e46a895f05420efc02b80b90c9a046c0b746c5848e1b12052c0a511b126760dd81bd0fd5266e23e871c8d9713543654999829e05340ef42a985520b5a4a6c23b12991b160a786c483b72dbc16c405183a601440ed42e985fe0ba24cbcb630b451b3e367891c932b315462d46ef8dde15ba4c9c8a10fed08fe11f88d092c318844b04809881625e219dc33b07ed1e2e3eb856e86af07c4289417b965a0aa20b2c47b06ae05ea0afc4c300fa02f4075870f1012057c0b2878a851f0a3c05a48ad915a02d24c7c5150d3d05c66158170907f20fc41a8864931b20cc22f49838dba260a4c4cb2d11b2113418a8c211846239c3bc85a081e303c4197853b0495261e60087e88d9f1b3c5b1427b85fa09ea4c2cc71182a0a0644a8c2906aa0a04245408d811a09ba4c1c53b124d24d60f88005126a06da07eca8301fa2a020d7cb05160e1c640d787ee924f0d9c49383609303240c194422d877a101c18081eb045925fe01d83bf05fa1fac13d497781da068c035497585ae168439b82a892c31abc16f4953916a23922b6c56d11b11b3e2a08b448a931b3c16b41e596b22d6c0f28548825b0534096428182e20a0418c483b968a2d8c467883b0b4125165a28adf11aa2d8c467870b09ee11fa2d2c2d70b4a079e5ac8b5b0b42079c0f2853892130cac66742d380aa0b4a47ccc210efa308a464c33b12a1224e16b846f0d9f17642d2449994aa2b7c36781f1000a12622e1cc211846239c2e1483b8e6e07c2087c10f0a5116de56f88d511ae2bcc3a386748abf05c42db855e8fd3305434f478398e231243b4c8950e8b316c1aa881509151cb65be82dc811f00ec0474037806e2142372cb0f01691b3e52a88d115be23540f8847f0e3213da363c425160d1a7e61481708c0b206c1468103167a256459c86050ceb13bc0f8460581a629b2228cc2d0bd602cc4428c4d0c2e317c22845f796de17da2fdc1f1167117de16c84928bb307c429b45c1928a11322d7c5a7120a11322c4cc031829147e29b8942898f316c23bcc2902e23122237cb05160e06dc105860488072ce4201445190761142235c00509ed100e5a1884f169a25821d3cc491976316c40a42d996f20b6213cc279121209da1d0c61710661b9422842bb87d61bc40fd841f13161be421a427191ae1b2415d402d805623441d4802d069a2352016c8e3079e235c46e802b11a20e841d4846b069a23643568271005a17dc01e808e805b238c1e683cf11ae00ac46883a10752147c39688e1101e121446e866d08060e941d381fb11b2147c047802d08de06943168476890b1e0c367446f91b2082c26084ad051109c61d083a905fa19d4138846f097111de1fa841508461bd446d446b91a600ac46883a9074e025c1f74443868e32f2213c8c911ad100e3bc858882e72354201853b034207a40b9412d837604b21fec4c7084d0f96101847686df16641fc436380ba0d7a1a8c89f113a23c21a4c5a70899078e2aa812310a50496311862503c1037e3eb87fc811f0bf4138406981be234a015c3a507420e9c01588d506c61b1c24288d90986237427e88e111c601a43c783971222165427c843908221d3a034c8e3079e235c1d383a906c6027c46e802b11aa12141d283a1011e01a43648125127617ec24183e4824b069446c84c3018e238436d87d3069101a601588d506c60e9c363848511ba0ea427f88e111c60f3409283a1074a2364261808f034a0a241c38cc9018e114c65b8a6d01a62b741e78af109de235c2a581f1181a0f1c40d828d0b82) (ReplayFast.packedGroup 6 0x1aac33586890991129e46b873f0a821f1463c8c430cde228437e8b05160e1c643078609094e120427585690d06229411584c10c791aae39f87430dea130440187b90a0607b407987b68cdf206c1468af115f6235c01f8a57121e13bc05a8b3d166e2d4c29a872d03e2144c5b182d90d823034298800b0a560c942eb853d18aa1da4536883b180518f642481fa87571ee41d5403f863a203401f81e08c732384009886f11ba13d43368865104620942a388d3116e2532301cc010c03213c16c454791a20c7440681e107ee236227ac72100251216300860311e10fde46887ff08c608fa1e2c4c1099e13c21bac95507ed06be11d822e824f236431486af11f5004e00988d2812326046258c5f0a8d02364118776802723540d7801306ea004c46e88b7035e0bf4218808d133a2692046c8e3065e2fe421888dd116a004c46a809111b22d0c596874711c2069445988b1035e22dc3da890f05fa025c1e28bf90862238c46e88b50026235404888d90a822d0c56f881b051a2cb459d8b5116ce1d1c47081a5116622c40d788b7129a1ed448785050dca2cdc42782dd0d7e002c2e383f3181a30642e882fd012e1b240c08187129a303446c83d5034a315401d808d1a1e31e45fc853d19ca136c17182e716de02ec16c87d31802049c3b48c4305d21ee434a86f5090a257a1e2caf30b6e14dc29e8c550a822d0c56f881b051a2cec5a88b6714ae243c28286e5166e213c16e86bf0016171c1f9894d181a30642e885a3180213d405985eb182a1f146878c7919ca0b9c5b780bb0fa624d44c08c5f18e222541aa848b063231b462d8c4b062a29b21bac8db133a0efc047417581a629b2093c8d91842308c473825902ea1b6c3fd83f88123004c0d788dd116222d445988b711c623842188adf10360a3400588d511ae2bc43648afb012206943da4091921e13bc05a8b3d0a5602441a28343078902465fc8b4316a21cd41f981a50cda15d417e8c55129a025c01d808d1a1e31e429e8ce511b22cb459b884f06ea09241a383eb16de18f448a80bb01221bd417487b88027238c197801311c6236c21888dd116a0b6a009c8e3065e238c21888dd116a004c16d407581e612ba009c8d90a822cb456f8013121e141446a80750e8e1b9459b884f168610c467288e111c606bc46e803b05fa023445b894d0a7a22d468786390b6e14dc2d18bf910360a3459d8b530a6a0b7435f83d50c42228462a8c0d012e31e417383f507ee02ec1f882e91886015c3eb84c10d02133c09384f080af2fe46008adf10360a340058b2d167614ac487850511aa1d1c3728b3716a614d41f98c190ba21da461185c30f5607b402b4639965a2b7c52b890f0a0a23543a386e5166e23644278bf910360a340058b3b0a562d4c29a83f307aa22dc62a894d012e31e445a89250d922fe416e86bf181a30642e88b4311b215043108b2d03e214dc2d18c011a1e14f41fa83f707e21ac434a85c30ed2310c174c409058101d646e88d90c4222840d788b7129a10c417e80970cda238c47088d511ae1b24174834506860f1435582490fd618e41a3820500ea0b9c42e807d01761224335866f0de90ba646e8431035e238447188d511ae1b2446c8621116e0bf44a68097116a19b41ba8249068e0ba2355c8b705fa025c17143c591ae1b2446c8621114222dc4a682fd012e22cc01d866d0aea0dd412487eb0c720d1c432820507d60f1443382e710ba09bc05d8489129e1f4c35586f503061df436d88a50982150c0be84f08cdf19bc252463d98862fe416e86bf181a30642e888d911420b646008769184623e42e185bb09821614420856886eb0efc047408d877602321a3c8c711ad004e46e88b511c6238421888d511b20d1c46d8013125a1b1431e866505b5004e471843111c2237446c834711b622d4009834305b5004e47188d50862238433681af11ba23641a384c30d5e228445b88b5134623341a2837511ae236c4a6809705fa00ec26d82e305ce18e443288890fd602ec1e2820507c6020413781e10402004c24284890992207a466c8db05b5207e339852507d90d1e45888b30c421ed2195c0d309dd0ba617382db07ea02ec2ba83f10de90a0e61682a2835f238c21888d511a2207c0d288dd116e269c46d81bb133a236445084c30d5e268c2c38439035e24b446988d1098625d438d80011356247a0d7c8d1103e269c46d88d90986069445088dd0d5e10e42c389a3133a06ec45b88e311c210c446a88d312ea06bc189828306822592141c8d10986228414187a91326153c17488cd089106be5fc881f134e2dbc56f8a55121e141457884ef016a2d1446888dd11b21abc0d288d714da126448e82d91802303460a881b051a2cb459d87f50e5a1afc27a800b0a560c7c60d85d1016614dc26188a102ba22d468788b718f2238429e8ce50862310c4c982a309ee06bc49a85ed189631842da8c7118da225418c835506560ca465e89a9068d26ae40682ff050d26a662a85b0934f237445888b3103e069446888e10f6b0c7446c88a109861abc3da497585ea247a40fc8e3065e238c218881f11a2238446e88b311620c7446c88a109861abc31087b4903f236c46e88b505b506be59688d9181a2fe456f81af0b4e25d44a147b58f56268c2c3848f0cfa18e40f080a711060fac38186fb0f6a1fe42b685bb103d))) (q (ReplayFast.packedGroup 6 0x132425888e511b610c4016840305160f6447080c711b9132647284310806310c68788db11b215045a18adf10360a345968b3b16a22d9c16e8bf90d7e002c2e3832508a632dc6728c790a7a315466484930b4614dc24c8a6c818f23443ff88d90986235c36486210d5e031c2ef84690b1d12c645a88dc833f067c472868d096218d446e44a587d6182c186449b916e237223cc32f081611641b5892688070cbc4be424d849a1ea21bcc6f906f10a4644282908803132428f42c396860b0c46d43d1982a11da1d4cb4310360a3400588db0a82171c6878afb16de05d418f84ef0bae02d41cd8b3d16a22d9c39686bf183230b415185ed110a117c419889518e2315462f428b85162372148c8af08bd0a2e59688d915be206c5788afb11ae0a44390828a852329b406984ef016a2cdc42788b711aa004c0cf88e3065e023c11d88e10a7a339465b843118aa22d468783d118f2236c46c854116862b7c40d828d165a2cec5a88b670016171c5fc83f311aa2dbc449428b88620a2c1d488b70c7a0a4417e82e48757154c4c5849a875322dc0cf88e10cda004c471832f11aa234c3e288d711b20b0446d86c9068e0fac31e828b0c4215045968ce508622b7c63c84010dd6310c2408411112e25bc4938d0f11961a442ef856f0712133c23986f308de16ac5b7866e8517235c470801311c60cbc46c82c111b61b24310866d08620a2c1a383ab0fe2203c1d4840287572384336801311c60cbc14588d311ae236c364834711b20b0421884010806102c1d589148807236424080c0880331e40cf88e111c6004c19788d911b63034298854116862b7c40d828d165a2cec5a88b670016171c5788afb0a7a339465b84310ffe295c4698a6d124a1f1415980b518aa22d429b84031a1e168c16e86c1064a30642ea8c2d016617ac442845f106622546388c5f05460f464be8c42879b234446c86af0c42220c3b8897a8797237435784ff007d0f1e24488e8833f237445b819e8753151c20587b90d610e962ff88d8873f130c35780c68603104444b8978833f067c01588d08583236c36486210991067e21888d307520bf448f40c18822225c3a74013802600b41e788e2805b004c1d28013005a00ac468402d91c610c400984a50b9a00b406082fd0582067c470841b0ce2191406f88d88583247c46940c180261734252819f11aa10c4470802d01820be429682f907960f1c1e688dd11ae0f44124839f0ce216a420088d908f2234c04b8915058202ec26186af060114b648f88d2860305742a340c18026173425283cb078e10c401683a911ba236401988b50a5a106c46a83ff11a6247c18783010b7e14ec0f480c08c63122431744a591c618c42e6802d002610c446c83cd07a2129431e83a90dd5129625288dc8a3f1ac42a344a591c2228406f88d711b61b2447086210992228420f84a50492147a252c8d711b61b244708621099218f429682e3017626842a384bb0949037e26080de8a3f151c38e88010a3d18f604b88d28c63004c01588d0894b236c46b86c911c21c7c31885ab094a15d43a646398d8230622ffc4c30d5e05722e6c8b711b916a60f588f68993236c2d4867f0991151e20f86f109061c7229ac97308e5147e2418480845f153c11744bf897e1e2a016c02d002513ae31086db07f10d3626186af10a50a9628986ce816f1eac33581ed00fa02da032cc2300ca07b42a287ab0b85019603280b7054a01f4335430b83761052115c2450699062e31086db0ca1011e0c5830a807f237431086c905bd004e2188ce511c2238c336801310de237445b88b5007e236c20d822b10ca208c41284eb0862238c00988dd116e22d401f822b0cda21bc432834511b6147c49086d705b6011c0dd8251123e234a28fc8d911a622dc019894d11a113ae22c88d315be23640198a57121e14144688c430a6230345a28d0f18f214f440d828d001623543e2851f15be2364019890f0a0a310c2988c0d033e2d146878c790dfa14f4336881b051a002c39f84eb0e161c642e386e5167a1fd45968b37169a2d8c16e83250bae2dbc16c86c10a6a295c48785050dca2cdc5a68b6305b2234460189430a6e07c4492453598aa1da228fc8d715e616dc3a386e516de2cf43fa891d165a1cb416c852b064a1b042eb851f055229b228fcc0318aa1da227acc7118da225428f44a78b9a1c8a060c8d10dc2025c01d80c084571c84009403f91a6004c31c88d508622384471886f11ba22cc45a88b1116e13d43368865068a208c412854719ca025c46c8621094e0f241ea803f122a0c3c3da82e907fe104c11686e111de00ec115403f95be206c146800b11aa10c467288e10cda004c46e88b7116622d445884f510de21941a28823104a151c31c88d9094e1d1c01f8af315f61b9459e852b0a8214c46068b6f1a1e243c2db8b3916a614d439683250bae2cb42898b6305b21b040198a5718861f142988c790a7a31543b48c0312860bc4536422b83d218da01fc8d9114210c4470801310de1bf446e88b3116222dc27a866d10ca0d1441188250a8e025c31c873f007e17fc31088a10cd619fc3d584bb0d5207844a7876f088e0c34452822a8bff13ac48a80bb0d5508ae425822a89d70fac2b484c10976107c2ff44c988e625cc34a44a78c42228404b8b6f1a1e2b7c46b86c9007e2cb425389150176) (q (ReplayFast.packedGroup 6 0xcbc201839f0946310c33f87ef073630b415185ed110a117c419889518e2315462f409191b215bc46e88db00ae05bc44888e11322238c46884c30ffe19b4197840301820f32047c8d109fa0fda032c16f0f1a238202bc8d500ae09ec0b7878d11c1015e53688db11ba15d40af88d502de22dc470878f02e6023c01d82fd04de234c2b7802d1122025c5fc8241048e2dbc46c854116862b7c40d828d165a2cec5a88b670e5a1afc00585c7063e303460c85d1114218843e2853d18aa343c63c8ce50e8e034c28286e5166e2d34427890b05b202cc60085eb182a015c03288db11b215045a18adf10360a345968b3b16a22d9c39686bf0016171c18f8c190ba202cc2f588a10c421b2434d85b70a8a1eac16185c30b4e1a7c226809080cb100452b847f0586169c0b8898118be31c444a835509160c646368c5b189611344c48065030e2bca02bc8a105fa235401d8207024e165c13e81ed0a8a268c3d28c4300ad09f645082fd11aa00ec38782970b0a310c340805682e7237446d81730c4223620b9c66d11ba15d40b7815f116e236c46a817311c21e4c38688d3012e00b42b788e3065e14c437e899118aa224468783d5079231e46068ce50e8e2d0c56f881b051a002c01d82fd06f6236459680bb0a82228459d85c716a22dbc5b3872d064a175c1e881ed0d5e12bc3878a5704fa243c49284cd0a0a02d40f8891d05860b6460186c109350de64878378892707b431b427d85d216a413e83fe87a3236445085450f56107c4cd86f082e70924390808e82bf235401d802d02e615bc46c816f11ba236c44888e307920f5419785bf0e9e0304077840711c21e3404b82fd05e612bc0af432980760bf42ae4173805a15bc46c8cb702de15d467288d50e8e2d0c46d8adf10360a340058a6b01a614143728b3d16a214ac39a88e308a62cb459b884f05ba0c941948bf90d7e05cc63c88911a1e100c62188e118aa14f4664849316de0b62194c32918f215d401688e307ae23543a38adf14d6034c28286e511b62d0c40d828d167a2d4439a800b0a5615bc46c8b2d166e213c16e8325181a14c42eb832f02de22443a7840b18860e6c6878cb719ca238462a853d0bbd0ca60b7878d11c105ce45b88dc82df15d4672856f11ba235401687471686236c56f881b051a002c47188e100260f5c29e8cb7181a0cbc46c8b2d094615043108b3b0b8e2d445b3858f18f20ca45fc83f302de235446d88dd0ade238c009802d07aa163c0b983c901de22d404b88d905fa12bc01d822d065e16fc06082f302be1d3a0b9c8d50652163c46d857511c615bc00988d90a822d0c56f881b051a2cb459d8b5116ce002c2e38bf907e631e4229802d196e238429e8ce511ba1d1c53580d30a0a1b9459b884f05ba1afc45a8d0f0806310c6648c550bed05be468839f121e19fc28287ef0dca175c59b884f05ba1afc60c8c2d016622d4687840318860a8c2f6888508be20cc44a8c7118aa317a0afc983034205cc0f4815f121a05ba194c5bb11a200b42ba88e307ae14c460688db0ade235400988d90a822d0c56f881b051a2cb459d8b5116ce002c2e387470b76295c48785050dca2cdc42782dd064a175c2c78c79196e238429e8ce50b9a343c2018c43073631542f58885065207c4492432991b623642a08b2d07ae303465b8b430a6e168c3608c19185a0a8c62f8c71112a20cc1948cbb06322dbc63682c318b6300c1e845df8bd6221422f8833112a31c462f82a3185a30643608b6f05b1173645a88dc8b7715d401688e307ae1c84298858f18f2236c2b788d5002623642a08b4315be206c1468b2d16762d445b3800b0b8e19b446e8621065e303465b88e10a7a33943a3839f0d5e130c33f868109ce0a241c682bb14da1b4c06985b70a0a14dc372891d05ba168c19286c10bae306461680b3116a343c2018c43054617b4442845f106622546388c5518bd163e45b88dc873f0e7c46c4575805a0f3c471456f91b6236431388e08aa7234452b89248a77264448c452d87821f6227acc2d0165134e62d84f489371e843ce8c4318d21da223cc9430a8223621ecc53117f10ea6218862711c10de628286e484571bf43a0402d91c6126c21888db11ba00b431088d8805b237446b822b11b61b2446c8379005a1e3447043798962234a13ec4130dc108ae46b88db11ba1b2447083d9005a15d446a849b04fa1e341158379065e0efc25187ef0f22236423c8c43196e339463c853d181a2fe45788adf07510de646d88d70d921e3c3c984d311b21e3442e872f129e122445988b10a3e234431e837b01760de40c1451f91b2228426186af110603141e3c7750b7508ae015822b11a109f601688d711ba0f1c470878d11b61b2446c84b111a509ee11d803b04fa09ea258c94d06262344258837a89930bf448f43c791ae236c46e86c907b200b446c88e10f1e1e4c39083c6880320344b043c78aea10043e089730f7a151c2208681078d100646b88db08021ac43dd87bf0f8e14bc24485ab072d12c6357850085e70bcc18782e6879b255c1e6449b805a23943c888e086f31d743e086b085230b64145cb37109d00b647188d5077e00b20cfccb70bda3184148402d805a0cbc47288b511b9031e1bc882a805b236c470819f09362b7c40d8af115f6235c25888e5005a0a2c46c8b2d121e13bc05a8b37109e) (ReplayFast.packedGroup 6 0x31a23a1c9390a721682235c0f70c2a11ac0d4473587661eba325c3050076192a14ac29511b11ca646d81330a3908f619f823c88eb236435684748d2f078438f8630884b2c1c5828b5916b620f434b84248b53047414c43c5982a075634f85a91845016e36d83eb078a07ea024c04900b60752389c6150e2606a2145c8d9165a0a2a391c1a50c5a0b6a385c8db0b561b2436d85348de32344075892e8dc72384381855087570eac470442791ae2204213463b893a000c11945f791c20fac381878d0bed08f61db823c866f108c45383f4847b08f43e5425585f201ea129c25504a60cdc31d46d390f221fc0e24337825e0cda365c411111e0ffa121c3b7048611fa25ec8d9097a200a19bc1df066e23f221ec8e508160cbc21e464f91c6106c19788548c8311f409b46238e3e1ca230fc6ab0fdd16a634f89350ef230821fdc9a918dd0236395808c86eb23941ba83fa8a9b1be43a044978d92125a284c8df11a213fc3f986af0986193c2a6407b91a20f7403d81f288ff05443d7441d921e1072238c47108fe2352211c42311c5040e0818b05051a206c56f8add12662c1a15fc09f0a110a9e468803d057d0a1e1c5861e82e7188c0b941598c820a1a063c8df0ffe031a095c15911bd02de3d880b6809b0134469406d91c6236c09581d700da08c20f7c2a703dd05b60b688d48803100446e406581b60192275c4eb11b1029e05580a686530ca44684309861216a231ec7930d9512fe25f88de81bf037c46f458b916e23722bdc57b11b508e611c863c8adf07ac2b7453591b614d42c5424d8682093218ec793063908ce1198c668c17182c13342a5854a22b2367c42f048a25d2363c01d003206a2355c023003e06a234dccb71319193e087896a89d3193c46a43f187e213a2346c53d188a16c22ffc2110939107620e85fe809b0c4c026461f91a20e241ee861f03d61b1a13fc33504fd115e46a887508da115a17bc8d510ea1a32177c2f705de0682119cc6905a208ca30fc8f50c3e12b2346c5950fc91a2644088f28413237c17c8079058907de0f9864d035a0a1207ac1f701ea082233ac931032519c619788e28cdf21c401d88d484cf099c456444591aa1ad4222463d844a083231bc27b11b9088e47186650446231231ac99518e511d623a88d88c171b942a588ac8bff2bc446b88d515ba152c33a406380c60dda2b3c7dd0fc223c21c0c3f1114e0fd2125c8e3070207ca107c20f0acd08660f98219049507be0f782d88bef2384407848c8bbf01f421c45d398de0c622e6c07d0f9a10e22e5c07d0589009e01381f280f701ec05e45bb80f202f2043c059010d168e0f4820882c719e40b181fa887b10f4472456f861203e2158c56f0f0a0ac2133c50711ae2bcc57d82668b2f2cdc3fa8b530e69163e46c86bb12b5013646981df0a9e013438a41ef921e141c57d86e5167207bc36788d88aeb11b443b85da881f1c7c3bb408f811e0782154cb4505510c3e18b830f03410ade4698a6d0f8a0aaa0dbc5bd0b5a09ec02341a9960a2c1c0db88d50a96235c3b581a881f30ef4207404591a612b436e804503ee03e415b456f838a1e1c158443d883610f21c0c4ad04460e022aec46d0965147e183891e80cf019c1af43f187e22382263c39b0bd512a6326819c8937026c1714475897613e222fc6ad0b3e155a1e6c4c103150c2e0da85f482af055c45a88e484c7225c2404157916e22d419a88e311a609ec1e688d1049e0c4c17080a1013e098c126829702ae0c2c09788db08ea258446c416d91b216642ab816d07f111362cc84ea8807316c28d8c6d12060f421fbc4c309f10f9e3f381e087cb238c0998828835306a40f9426384c622d447243e183f20f821eac319098e31b2131c24f066a10bc13143d387ce1b821e8c8e31992114c3b6426384c6234a14ac6291131056624083eb100d055e0ac815683a7236c0fc81d284cf0a943e786e484c722dc02983d3123e0c4c133826305c20a541d880a3014201cc0ab43cd849e1b8a1d4c1a505bd074e46d841b0266074a1c1c41b07050d3659b82c3909a0b62152c5050dca1d6405a412991c604a41c58230852f0c4c4b2415782ae077a13ecb2d166e0a9446c427b886222d4472426b869a2362103cc0d0bae174c6108c2311ce30643bc86bf0952067e5b182dc82e722842cb85cb11d900b601688db075223620b7c15f04be09ac3cd415f84be09ac171402d91aa0efc01640c187ca0b4a032c0d10b3a062a02bc86f0e422192016c06500ae23440b7866d11ba00b446d812711c226443c78793072e03041eb88e28183236431086af098622842c3867d0a8a0e94093848f014e07ec45988b10df61c0c28f8767086a202c048c8450ad90196016806507ae238a032c8d5005a1d1c56f8057121e141437288db1686206c1468b3d16a21cd4005852b11b22cb459b884f05ba0c9446884c311ba1abc310816f00ca1fb463c856f0aea339460687210e5e2fe435f8c190ba2238429e879111c60e5c6878403065e128c2c18c430fde0e6c61682a3033e312434f8c1518022dbc16c406580ca00b41eb88e280cb236402b88d111ba236c31088d5005a1d1c56f890f0a0a1b945a1881b051a2cf45a88735001614ac0488bf907e6019463c8c0d0ade15d40b788911a1e32dc6728b2d166e213c16e86bf18321744470853d11c6))))) (q (q (q (ReplayFast.packedGroup 6 0x7c609281f087070e0c46e432d865a1cd21c8c50911b10cce314870a85e30fdc46c42e3916e237215ac0db0bed029e05480a6854b05341784267916a2372112c4cf044902e62bf80b8830b189431e412d81a20612027c8d314da034c2838267115a182c152828d029e0ed456e8a5709de2394356851904f622dc027820509f600fc46d812d133d013e1fd8bf90e4209ec27788e505fa22dc470888110ea0e4423686c50d5a1464027859507de0dec2ed824105c602ec2f085dd0bc61d8447181fd0a7214d2027c27b09de239445b88e107f62fe4390863111021b145b7869700021c140278947068a238c29c8333056a1cb41d8841c8a732394066439184f6188431586290d4a236c38f86970722238438288b71102013c4a3834511c61c8a027c8610d9e013c31188de8a33025c469448187321202286c245085e0fba278c1b50b32176a027c245085e013c26444ef916a237224ccb2d0da911fe295847e81cf0ad459680e689231cb415a447f81ce0ad223cc88109b10fee1fd828d0a0e034c536445d81a6141a1fdcb6f07f60c7a216c33f08fd107646d8b430a82183a1fec83d0d8e18743a143fb801614ac5968b3a876b234c53687c506210ec65968b3a86672d0c46d800b0b8e14ac2a08b2f16750c6e3c888e085e304bc19942a985e20aa2166cc0d182a0882165ccb70bda2214380869a8567249c373888683ff041c2f94153876a054c1d84139821a04e2043c8df043a021a004c1ff06360022154c47905510abe07b80fd0a7213da147c6b90aed0a2e15787ac835b235c0d6828a83a3235c1eb813303a207e402986748517235c0fc871684fb31142da83fa8467234404d85ba821b04343ae422589821a043eb84f082772344236813a8443157c34f41fd916622c41fe41f391ae06840a8819883e307842ca863283bb208c46c84b503b3244423a41718d3e05c44ae85a683a3235c02983d70f0d073647182251189072648888dc838f0b3416581a08387091421783b0833b1174320418f91aa21dc2328554830f2a0c54080f70afa241205cc1d903a207340ee84910171061606d873283030efc46f821d05ea021a0bfc8d510e20a120bcc675032105d617e823b1255053e46b8af10a961dda073c5970e59033633482da8133107429b40698bfe08ca025c56718cd00462e885d512ba3062002c00511a500365968596800b238c0bc800511b62dbc16c88dd11b2039c006878515be23540ba88ad04fa0d345ac8939084a20f40e181f109de2bc40a781db04f605d456f84ef15e2154c46d8b2d11b223740ba88ad166e29b44408185168a2d340e381bd0d5e22dc04c85e700222954034809709b6012c05d842c8133017c5368adf034a02643f580cd041e29540f980fd08e105e6147827d0b6e243a008cadf08e2251407e8538800b003456f88d50022234452a890f115a09f446e85b70d922dbc16c8a6d093211c42778a8301ee03f4578814f11b2076c357896100022034286817909ee00140f9814b03920a2a056c90f09dd0046006805f02fe02b4218817514da22b413e801082ff02b4006805f012e1df400a80cc82f306942c140e7801a29b406988ad04fa16dc0c38adf15e213bc24c87c5056607c446c88d5084a0d341e5843100be039c008c0d3002216da073ca6d01a622b413e8adf001a16dc0c38af109de126446e805f02f21df2056c8b711b902560998758809f1e5c470400d801a243a017c6af09862284032400d95be2354456827d11ba16dc0568af109de07c446c8425069a29b424c87c5056605fc006802f01ce1faa017c4310e6e1c6445b8095005e07f436486eb11c2237c26183eb12c2013c28885190b56016c40683970ddd05fe45681db11ba09f42db8adf015a2bc42778a6d0932039c0bcc015116e025c06640e7801e005c0ed40ad915a02b45b7828b05b1038e47087030eba136a066c7eb08620fba058c7210a8d02b6456827d11aa16dc3c28adf0b1629b43ce88ad04fa16dc2c58b6f05b22cb459b81c703f223543c58785012e038c066818f090e02b4058818102f103360fc8b6f05b22cb459b81c70f36025c05d804b0e0e039c0fc813301d603340ce864d04421b1433440e781ce01543ae843109b5038e06e80e302fe02c405681788f3b295423888d901ee03f45418a810b021d0c1a681c90f3a00140a581f28f3b069446e88d9150603dc07e8a810b021d0c1a686c912c21434357843111862044208897887071b244138400809707e404b8383009619a42714383890e03b407584ad07051e6e029831300d1162e468858b08621e6c0de81bb0fd51e6e04b83ee8f1705d4456827d110216da3c3c8d702662072228c6bf0bae30641cd84508f0b0cbc471401181a600440068adf11aa1dbc36288ab09310d365a28b2d16de0d32253c4a705b11df60ed88ad02e9076e0ed866905151dde57d86e48edf1fac3b6c2fd09350eb65b7872c838f073c0e38b4516b22132171c34505c60eb4440886484fb09f45b782d88bbf1acc2ef80bc8c1f2d445b344ed98be316c31a84ec8abb21d42ae4609960a2c1c304860f11e11c4e30e87128a67130c29944e9823a13a23b5c59f15bd1d663ac88d68ecf22d4472410d821a1d9a3b4c6af097919ee0fd86db099e19ea3acc3d703210f6e472841b07e900261ed80088e9b167c2ed45678ace) (q (ReplayFast.packedGroup 6 0x1ae20c8c51f0a510256471832f0bce2bcc0058a6d08ba2bec2ca85050a562fe435788e1098606dc04a88b703ca10741f98b4318f20efc29e800f19ca31541008055047222d46878207188608742058459127e1d3c1b9819083cb196447181a3865e0c042c3409580aa1abc2f38a6d15e6117457d859518aa003c67284c311c214f40db88db168a22d445b8c7916de15fc396800b0a0a14ac5fc83f30a0e343c10083bf17f2238c0cd8095065e068c6068b2d12362cdc5a681e5023a10e418041e591c60cbc5fc8901055a310c0f2839b120e0b2c60085d4836f06dc19788e2858717ec23583fa840f30342a08b2d166e2d340cf820712360e6c1658283046f308461188f911ce1de43c08351110506de2f38af314da117457d859511aa06dc11b88e1116e2b74195853d0986003c6728c55116a2dbc4718af3001614142958bf9083a0fcc4698239181a0b0a16bcb4317f22cb43cc8b370c02300435281d505ad08e6469823b108e08e414b42c397f21cb42838d0f168631e4161891b188625444ba8241048e076c59687991802176c60a81d50a320b2a161c72d0a0e246c1cd82cb0baa0a0c6008c211846180415087790e2617ea11bc8d5098619641808236854707541e286150bb106de02a82010bce29b4579845d15f6165462a8bf9001e3394470853d11aa2b7419588db168a22dc63c88b516de15fc396800b0a0a14ac1f98507036d07565fc8c15078a1a7c30f85d8836f343c471809508363034596891b166e2d3433a8c010bb6305416582a308b2310a07dc4e907dd003e21788b7048a03ec00781b702a20cb20dbc8df12ea234a007c0fb02a222dc1d78b6f116a343c63c8c5511c229b42f38af308ba2bec2ca808702ae130c29e8c0d001e234c36785df1886295465b8add11aa2fe400585050a560c7c4718cc908a6184c5a1841d0e5a141c48d839b0c7e17ac62f888518e2185c44a8833199e33740db851b07a232ec18c8c6d18b631240ea8c15180218045968b36801f03ec1d788b7010e055c60688e10a7a130c65b86af02a2179c5798a6d15ba0cac46a83a317f2002c22e8afb0b2a14142958b6f063e22d46878c790d46315446d8b450afe202400783010e5a310c144850712362cb41d2839b166e0b0c2f58b4d18be221433a8c711802225460a883311c63324229838b0c2e333c3f78cdd0d3e06dc6248402866b042c08384b2865b190446a40fb848a0cb4471400f842a087410f84c3066a0914357830112f20d6c1d2800f0bc203ec1f584cd060e247c46946138cb20c0411b4087866a0ecc1228086838f237c10e840b058e01640e345158bf60d5a0b8c51502e10fa6309804a81f704241f4404591a612b407d80448dbf04cc1eb81788d8323542cf843a83fb1abc0fe80c48d7f0d0c06646b985961a9628485d48d372cb436a86748a671ffc2994699968a2d3446d819f05ba0ff4347cb2d0bb119d62db83fd120d190635784c309f10c863578b2d097a2cdc2e18601130d07565fc8a6d11a62b7446a869f03aa3084611818706420a843bc87128c7f2fe453680d311a617541418c01030e0fec300463d84ba0e7a319c109020e14ca2bac59f0ae90cf619e88fe87d3041c1f442c791be087420582c68c63237c10e840b05890d4636686c306a1189607e81e68b0b2364310868507f107b646c88a1018a08dc0f6858489e713bc4a18bf90692187c18a40ab815202ac279435391c2315429e8c5b18e231b41a94623853e0a0a30ec417082623ba1f0c3e111b5098e13188de8c1703dc0d445ff91aa21d449d45338d5e14ca2fbc40b12f117ce3b488d8822702b42ec8943181a0d240c38314810f237c20582f5010d003e00786690225178612282fd085e126a176c4ef0bb203dc17645df848a13221dbcb6f0e59070e1db81c28bb713d41fb80b2829f02d40a78ade8bab0a0c15183f792ba3052014c4ef128500960148025032502d61fb86e5016a22fc05645d18fb613a210cc4a1043105e60bc88d68b6f2cb42db88d88b772364310854500ea08922dbc90705b215045a285d889d32374471841b133a22d448941c7838e19320f6c1ed09d1169e402868f0d321dd4478420991be087420582088b2b1b943e780d28b1f17643e784ee8b1721dc388458391ba236431088d9114223742cf86ad05be195427044f3901a1ad4279445f88be23522bfc4fb0fe915f605685d8878f0f1c36d41f591b607d44b4452f91b61b24297436591b2130c450858e86c30d9449e83608acf24fc03386de88ff2d340cf440f881e0782161cbf905060a8c3f78c150d5624e460085fb0585013e45b804e81a7034c37280b5117e0caa027c04f129a234a1bcc03311bd039e46a8add0a960de2027c04f01cd00ce37e88a10a7600ca073cb6f01ce0ec20d8c1b108fd039e27884fb0a56039a248c4f109f614ac20e84908abf13c427d852b0fea124229cc5df11b114de39488e28623117418842a3985e0a8a28ccc2f130102ce61780b28a2730b44c040118d820042284c6c11835141e35f801085bb2d9416e42d996ca0b62081c103167514160818b3c8017040c005428d851a2cea27dc28d167913c6146800a88e311c428944ef88e214da1fdc47116710fde48785048763243c28340d381a6141206bc0d709e1094e0a8825282b318fc0ac4233802a08ca066c0cd11c9) (ReplayFast.packedGroup 6 0x1a4c2cc84ca81d30d5c2db407f80fe03a20e3c1a50c5a25420d3c1c50a69066e3f7857f0abe1cb42284195834a0b7a0b3c68f128504c627c80048213178c2ab40738bf601ca07cc24f085e09fa007c6a104f6003a075c8df05ea071a05cc40b043a0bd43188247048223fc392403391be1ffc10f853b0f65003e4718033065e003a019c8b511c9003e07c88e302622384007824b116a02e439082010b7e059c46988df00661ffc26186af00aa0efc11d825d0c7a0a2433f86850d020e3415d8003021211a431984ad0a4e027c38a80eb045a1bfc18785a282cf03e446f88e1001e00cc47181310496234c45b891f09861abc1df826905120e7c1c686a30cfe139c3ff84c30d5e18cc08d86db07d61cf438184348173234c36686c311be238445b800f116200cc261824b0bce080435780550cda21e43ab875302f20c3424683bf0ada02e40b3826904ba247a0b3c8df09861abc1448373073e1b2c4ab86da826303e4470800f11b6237c18086a30d5e237c261815d0ffe18cc1f5891912ae1cf413e40f991a603e445a88e5116e1b3a07cc8b511ca19c445b800f05ba238c39088b511ca092c2f382010d5e015420584590b7e25e420b88d301f222d4472840b12f2236c46985e711c6116420b85bf12a222dc125820100aa19b40bc821d02620dcc0b3821d11a6102c1df82f5002a0da413c899882cf0654177891f077e1fac13c836881f3136441f883101f22394205897911b6254400a8999008609ac17a863081f3066c0d382ef0aea0054190841705de234c205813106e6153c173830f077a03e40b382d6864305e4205821d005a172c21c4279823a010c13c863085bb22d44728671116a2394205824b0bce080402a83ff11c60b741b5821d124d0b76472840b07fe238c0bc8373043a249a16bc21d06d1005e1d383d0802b005c00a87eb12e90a1627e88df0ffe20341cb86f302550a0634f851884c71a7c1d3424b91aa003c47086af08ae21d419a82630502003c360843b023a25c4469824b11c50a0645a88e484c7237c3ff826311ca235443a867111c2115c35783350876047446f83eb09861abc4b8846d0d461a2c29982fd11a6247c0b7825d09a2255c408427d902214ca131c8df0f22098a125c16f1201003e00788b511c904a6094824a84f30e7c13586570caa1e9c3d183aa83232cb42cb418d85ea087401c82c7117a214413c400f84f6003a0b9cc01031900c646988db00fe0124243400f91c21abc01882d7001e237c261831d011a05cc0f0847d116200bc47083eb1142130c36686af04d6031444183c70df61c0c41b8434823713240c8400f85ae234c36686c30a8225c463c8031001e33945fc8c5511c2179c579800b14da117457d85950a0a14ac3578975049208ec1208c0d02362d0c20e83f3116a22c46878b6f165a17cc3968b370a0e246c3008c010bb630541428747064209f468788e305ea1b343618ce518aa179c100805510e20d9462286a518be17c41408865068a312431a8c5b112a0d54245831918da319c63482d1059e19340cd82dd133109f628c8adf18be0cac2f885d9128609f4261853d046e31c41a4889518961d12142cbf918022cb462a88e111aa2b7430388710b3e0d941958285188a063402c86a5189217ac276427d97f23114624863518b622541aa848b063231b413e82d10b5d0c865968b370c02300460a86af06421a7c3d58351913619da140cc5511c221e43a5804b184631c414042dd8c62010c4a8411b92e20b5c4698975048e090401886af0cb2267447188b5019a0d0c33280c50a9e046a16bc97118f200c40078ce517f2315447085e715e6002c536845d15f61654282852b04021abc02a88db168a15fc1f988b51a1e2dbc396850705ae237c621853d073617ac47182f111aa2b7c3a386df065617ec6068b4d0b6e30043528c5f18e222541aa848b063231b462d8c49078a2cb42ec42d7916a236c471841b08b10ab64ce891280e72d145a6868f05b901661f4849c8083085c1374039843a102c02c4031840201cc46f821d0816234c4b8897505ea090416380590c620db415683bf124e23fc033856701121fac2a7803900860104018826e855b179c5798a6d15ba0cac46a807311be25c417a863100fa0d4446989750476303463c840b188a32dc0078ce517f23154470800b08ba2bec2ca85050a561abc15688b51a1e25e45b7800d075a1e6418f8507093a0e6c39d82d686db0cbc471435186a20cbc471435b91be0c1403c863086a3236c03988df0816099c4bc432d8c72188a156c10b020e0cd42b983c10b510a8e48383fd0b6d08e6208811d06c107965a2869b11b501ce62a88e10a7a22dc63c800f19ca2fe42f38af3001629b422e8afb0b2a14142958b6f063e1abc261807303ca1074396850711a622d45968b370c02300428485db1a1e08dc16581b78506144c621869f12ea305411d8c0c80e701cc19788e280e701cc469418d97f20a8a04ac2950992247c18380ab072e0ce40c6881280e7236c04a84c30bce0804357805511c604cc0db83bf029a05e438d8072836f179c5798a6d15ba0cac46a88db11c6106c005845d15f61654282852b17f215fc1f98b4511c222dc63c853d001e339462a8b2d166e2d3434c85070d4e343c22c8b6f188619d41cd81b680e7138c039836c840f300435241b79802))) (q (ReplayFast.packedGroup 6 0x22541aa848b063231b462d8c4b012a0d22032cc21120a0964260868103d9004e47188d300260304362806511b6074c0408665083622d41fa40c191aa1ab42cf88710dd20302032c8d1002622dc17e88d311c2051445a8d0f0a82238c29e894d011a295c1d883b514da165427d8c55181a013c5fc874700d62dbc672806510322bcc15b85fb12b21cb4283891b01f2239c27a85eb02c617444d240f994ae234445b88e1028a0234032881915e60adc45a88b11166042c0098bf9116e2344469894d181a2dbc52b83b1076a29b42ca84fb0e8e17ec4ac872d1236013c28388e300d6339468786210a820514470853d18aa2284083860115be3004356859f0bb617ac0b18c2118460f1c3bc80f90ca1041e0098bf9116e2344469894d181a29b452b83b1076a165427d841d0a822d0c1db891b009e141c471806b19ca2dbc01d87471a1e18840a288e10a7a31543e2855307f6180460085db0bd6041c6108c23078e1de407c84c904b207b20b1cb430bf6180c083c8d1129a303460a8c5518f206dc34f8c5f18e222541aa848b063231b40838c5a8217238c46882fd02c60412083cc4b02ce0d2207cc8d100760bf445084c1016e07ea032c013116e238c0358ce511a2234c5b7874711c2051445a8d0f0a7a31544a68c0d14ae0ec41da8a6d0b2a1f1463c804f17f20194085810711ce120c02b85d715e62b7c0f7860518021cb428485db182a06dc2f5869f18be31c444a835509160c646368c5b189603e41a4406591c6234c36282050cca238426a81450f26061425d88a10d3a01941f583ab066d058e47182da81830424060855480af21c402b40c181fe0304153414591c6237c197826712a104161a0834304f101ae1e7833f00d5004e00988e281f32cb415440df965a0a42067c6a90d8619f42bb409b965a0c9a02bc6ad0e99004e00988db0836026c45080cf065e037c46d841b11a6236c09983e103f208c402b82530851037e46a859f0b160e341f285210cda015a067c01311b6106c1a2882107e9026e00988db0836237c197864480270cbc47080cf1142188443788d10702026c07c809b065e238406788b505b6295c1d88b2d051a107427885411686171c1ba84071226105c2df8c5512a2310c687853d0c4223443a380df181a14c445b8c790026209c4458af3026a2bec3728b37169a067c19285d7073617ac46982b7012e0bcc2ec8b6f132e250c31c8c03059a0a0c6248c5f06a6316c6388c6d112a0c642458ce5079e07ca009c8e1065e033c45088b512a2026c62a82db165a0dd406f88b718f214c46068a5707620a3420e84f10a822d0c2e38359188614f431088d111a629b41da8595076e2dbc59b83250c02175c31c839b050617ac62f8c71112a0d540098b6f0e8e22d4687853d0a82295c468840f01fe041422d8af3056e17644a18c03059a312462d8c6d06320514122842c828b339424540f991aa1ab42cf858b08ea0cd42b084e102c6063c0c482b5081e222c32d855101760dea06fc0f90eb6015a04dc32f11c2033c45a82db14ae0ec4596828d083a13c42a08b430b8e31544a88c431a1e14f4468883501ba1d1c04d8c0d0a6222dc53683b518f216541db8b6f166e0c9430085d70c720e6c14185eb18be31c444a835501be033c46988b7116a20d406e832f12a22284310801281bf12d407f810508b62bcc15b85d91286300c1668c4918b631b418c848b10c23392009c4bb0cd6004a04dc8b5106a03741ba835d116e0934152809b05fa1b5a06ec8d50d5a063c0ee40cf865e237c45a89508027234404b88a111c2015410284bb0f2603244d083eb123e0b9c241825d04821fac4cc812f0ac611d408e8013087205e406784ae819312ec3c987fc812b2dbc4a1406b82a2070a018c0310c42238c00786af00aa01ac0ca81cf0396267404f84ff01ba0af405d88df09860fbc0d188730cfe1984340866303fe1b8c0fd406b91c6106c45a89128063025447188db083623840188379116a1162018c8e311b604cc197841b0d7a02541348055013e234c0fc803109fe238435780df00d6106c461845880d7066c46f84c311b606ec0de81a5065e04cc20d80550fd60b5c1df837b0e36068c2df891f062e083c10a85c904ca09b4326828903ea12b4064806a81bf238c197809500aa09a404f88db0266106c46981f90062238427e86af0c8a237c26187ff07320c0c3d980df09561bcc40689110c8e16440a2869100061474256866d079e14b4144423180aa19b42f4817883371abc46a845705ee21d419a8284812b09a4470827f11be02540468127101902564718453065e236c099826911c209fc46f853d18861abc04f84ff11a6015420d81f900622fe462a8a6d08ba31e46648cb705ba06940de81bb133a2dbc16b8d0f0462303417783bf04861c6c180809519ca08541d28adf0946034c0cd42ef91c6236c13484ff11a60cbc16e899d11c209fc0d288d5012b237c26186af06020252118c8d3062608c417d82e485af069446f84c3112e0c6c43984c905ad0b7647188db083610fc489423191a604cc18980090462011407042d783fe25b213fc8e311b609a427f88d30266106c0fc8975048e26741f1864884d3238c19782690c5a1abc00788db032a238c20d83f484fb0144254427989d2126a134c6af001e0b7a125c6f3101905de11d81768403) (q (ReplayFast.packedGroup 6 0xf4356859f0dd201541fc80dd04a6169c17e877911a609cc4ce81d6828b228447188d510e2167c356805508ea094c24786fb028a21920e9c8b31162235443886ad0b3e1ba431081d30b3e216c42f871d078e0fe20e9c1d30ab2197c1fc41d391aa1ab4438859f0dd2188423a83f90d6e123c341826909ca089a0dac16d116a237c0d3c7db03e9062e05d880f122905b613388a111b6238c46a88710d5a167c37484b911c2234c0b681a70986149401781d30315069e46a86ad10e2167c374826711b6228412188b311621f6c310845f11c2004c12b8af311021b242ee85fd036a14d40d38703078e202c3af42698c4213ac1fc8703078e1d9212bc8db0fb6238446988e304ce05b462188d510e21ab42cf86e908be22c44598059116e31e411888db0a822b7440d8a6d01a613ec20e8b4311a6295c1db84f10b8e0c943e283fb16de1804008839b015e17b445a8d0f181a339462a8c5f18e222541aa848b063231b462d8c49031e250c59681ec82db22dc3ed88d50d5a1884438859f0dd2095c48a8423017623540b684f90f4a1bd2133c8b70fb6237c17c88d50d5a236c310856111c20b9c05d84d7116622c4438859f0dd212e413385170a4612f4062853f12c207ec1e3800f086d099e47088e311b6237c12b8423116e1f6c17c88d50d5a18842b082e7017621c422f859f0dd2004c1338af30582220436485dd01c619ea133cadd103629b406984fb083a2d0c27888db0a82171c3ed88e10462234c52b83b7064a1f141fd8c55116e23543568c4510e2167c374845f116222cc02c88b519ca2dbc132cc7911b615045a18d0f0c02004405781ef0736317c2f6878280b31274308805883df30340c78b2d03dd0966120835b0edd095e3ed88b508b1095646f82fd038e173431840318062004a129c6e90cf205b40fd42318462234a0e9c3eb03a5090e06c83cc846322dc21985de834f236c31081a684471704625409b94ae303404d418d80a6236c0fc88e3031a03c646d813301e1063611188db11c60634099841b07ae05340dd827c831b238c33281cd03bd046647288d5031a042e12088df11aa0efc10e82f511ca2354205832f12a218c401c80430fd6266408c810b06d1088646d8b430a8211fa10ac8e5031a267421e41c3981a29b446981c3022506361df840b043a0cbc3a8818c841f061c13a42038e3a1d94383828a801310ac20c800883eb23942fb41f3801614ac596810283df250c0f6c8d30f8a29b415b858e83bb2d0c2a4413d8236247c23383070279074e37d84cc839f241c15580fd0397066c0f341c38692042449c87ee834709d42c7401f8a260fdc28c40198042007c00c88d1012e09520d0c4830be9066e54185811501034635680d101b611320b3c011015e059a0cacc0d09e614c419340af981a18e4057418f98063054110418998860a0a0b3c39b059504b61ec83268217190c256410996b604b45ac40238046008426240cb819603442e140c981b2036c2e1401b8032006c26240c191be0fac06440af85060f6410340138026015645a88e48097059c60140138096055c025801311a2234c02a81bd037622dc12882fd1255015646d88b711a2234c0258313122a237c02a88d510e21ab42cf86e9097203fc08482d30406142c060801303122382025c04b11a2234c45b80970a19012e02a88d510e222d44708013009624dc356859f0212030447188b7015e235443886ad0b3e1ba425c80ff05a6080c2858495073a0694046818902da11d40f0855b11d902be22c88de8097012c46888b70ac21432025c05511aa21c445a8d0f19ca238446888db0d5a22dc1d88add016a13ec20e8013075a303425c80ff0b3e042437481a511a629b406082d30f8a1c842988495040631541ce850b031222c4459804b11b6015446a86ad00262b7405a83b109f610741d688710b3e155c08486e9034a02bc26a818f11b61b0c33e86110215063e02c8b6f031d012e25a82bf09ca236c5b782df031e1b0c025418f94ae0ec405a84fb083a13c429583250bae31141cd83fb18f2236c2a08b430c0218e41418c5f0be2261452b8c0312862cb4277418991aa069423a88e311aa167c450832f097203fc35681a5096a1c3415f840f0b1619b43a9875711da0e3409a837f0846154433383a882f313ec00683ac80ab234402a88df116e234c04b8915062e0be4179891f11c6004c468809711be0be419783bf04120a1c205821d0fd601741b4416f87860c220a2c843012b19b41c6852080ab004c02a88b711a2234c04b899d07dd015645b88e300d6339446882fd0076013c47088db116a343c2a0808d0a7a228463c87470026069452b83b100aa234c53683b5012e02dc4a6859518aa2cb42dd8c0d16de13ec0068b370b86175c1d686010c7213d42f582f3123e0dec1208317028a250c60182cd036e317c638889506aa122c18c8c6d18b631246258c4306921bc45fc816f04b609741848977065e102c2df84ad03420da402e80950ede00b41e9823282c731543528c4918be0d4c2694145965a234446987c514da2d0c46d8a570bb213bc15b8adf15e611d440c410b85aa11ca083c8951a1e0e8207cc5bb03f501964508c2100ca095c05b40958c421ab427c816b0ac21c3a032c7ef003e0192040c23b181a246c59684f50bb217ac4cb8c01182a1a7c2898c5f18e2) (ReplayFast.packedGroup 6 0x44057839b18be17b4638889506aa122c18c8c6d18b631240c7869f0552305456f8c010d5a167c5fc84e111d60cbc390871d0406202c36940158062001c6218541046222dc45a8d0f0fb62384013853d19ca315452b83b10e8e0ed437284fb056e17ec4ac84f10a5608841928b4318f230345b78601002202bc1cd85ed18be31c444a835509160c646368c5b1892063c4a18b2d03d9001e46987db012a22dc45a88e300aa00543ed809500aa007446988b7122a0c5c1798a57076213c40188747076a1b9427d852b116a009c4718b43083a0edc192802d11c208c401880270fb6004c04a82c100461a7402a88b70316220407184d70e3a245418b82f305f2188445988b111420a840208345000e00ec2dd821709be07ec137877f023e04841dd81c5019e0ba41fc830d11e21ee401e4041910211e443283c10cde0102016c061005a0f241a282e907fe104c0b788ef0dc2012a030c8e10062009c3ed8013012a234c00e82c100461a7452b83b10e8e0ed437284fb083a13c42958b43076e0c940c584d711021d7438380e30e3a006417c8621116622c4450802d068a16ec30d84df03f600d43bf811f024201ec0e280cf00c60fe418688f1084600f2025c1e9065100f64168592805b08c444087db012a22dc4698c5511c21bac26b80310e8e295c1d883b50dca1f1453686210a8231e445a8d0f004e14f4672847910ca13745fc866f15be0194283855307f62d3404040238fb6062c44080e309ae1c7441382f9011a22840c28673022a03e200ec7db116a238c02a801d0836116200eca57076200c43a383b50dca13ec57982b70bf62564278852b005a2dbc39683250d3a1f6c04a8231116e234c62a88e100aa245418b82f309ae0be43e28a6d0c42150463c88b51a1e3034013853d1142238c6728b430c0207bc00886390096007c2ed85ed18be31c444a835509160c646368c5b1896007446987c514da18842a0801b01da026c3b58538803b00f4011801d013619b41e4822d065e11642df8adf107e187437085cd03d20a6a01ec54114ae1d1c03d821102961614596859f15be0652016c7db012a22dc46988e10c42004c01388e3007a042c3ed80950462135c01380610cda2194438821d00590186579806116de0072030caf314ae0ec40188747076a1b9427d82b70bf62564278852b04420c945a187db012a08c445b88d318aa238402a818b05f21f14536854118f222d46878027181a14f46728b6f0c0200440f786390096007c2ed85ed18be31c444a835509160c646368c5b1896018400d80ed013602f4359808b15bd01865b7854114ae238c3a3807b0422102c197814b0f7201843838b2d0aa206542c18ade807b06143ed818b09ae0be445084b510b604dc38e80e3007a045405b81fb00b615140798492803b303452b83b100621d1c1da86e509f60adc2fd895909e214ac11083250046175c4698019003a2d0c3ed8095046222dc62a88e100aa245418b82f90f8a29b4310854118f222d468780270a7a22844718ce50c0207bc31c804b003e13d42f68c5f18e222541aa848b045a102c19784ad043616fc18c830f18da316c625809b15be167c2e680bd05921b840428730811701f44b14027916e009c04a40158dd600540754027804e20841a288df0fb6022c46f82f90fb60b9c013885f10b6046445988b1026a2bcc46982f3020a02ec4698317004e20841a2805511be07d400341058fb6009c4108055068a041209ac14700aa1f6c0138821068a0412045c1f511b5001e364862111c6238416085470d02133c358853507be22943dc81350bca102420284410e3a1c1c223849f06ee001c0454105820a167c4188254828f237c3ed802710420d140fa8119004e217c42d814710462094406862111c22584007862f0e3a12d425b81fc828f29b422e80310e8e2bec37284fb083a002c29587db11a6315408c88e10462009c42f885b104231146728a5700260adc1db871d0bf60c943b98771006a01a45b78264828b238c1a081cc8233237c17c87db0dae0252013c0550862009a085c05505f2247c12088b501d5041646f811911c502a656f80d314d9009e0138095015103ae17c8247020a033206ec32b14d902a646f88e3116a042c3754095812e234a013c8df11c600c445a8095042a025411888b510e2167c02a88df05f2236c310856109b6219433688810152015446f85610dd6238c018841111be05bc01d82f9065e11641df8259058e00e410e841704de0534097875101d60214013819681531734318409584621364336847911a622d447188df00aa0cbc2df8031045a158437582f905ce0c3c12c814d025e0662018c8b70062253446940318062015419788e2806308c4470805511aa167c4388c0d116a343c0b681b50fb600c445b8c79034e310c0e9809516de18a43158c5509720234488846517f22b741f380b50a7a013c40d84fb0fea1cb4283839b0bd633945968add1036295c05a84fb0fea1cb45a288d511a629b42a987c50346079460083c502c50256470823102da06d402a87db0062074c46a887108be167c06e80a9104a15640a385dd0ab616cc11a88a111c6235443886ad0b3e1ba425c805505e20a9c26c80950b150376470823111c605b40da80550fb600c40e988b31162106c099814510b6217c38e88d510e2117c0e088a10972)))) (q (q (ReplayFast.packedGroup 6 0x2f631c80bc817f3084611878111f202fc2e140df91a629b43e2801c81370e2404d408799ca021a06dc207011502fe21080be814f029c05a40d799ca11ea068c40b0675033e28d806281371764305858e80c7018c04d40ab9992238c62a80230e1222541aa8c4918b602aa061c40b06e902fe33f836e8173144c05c801e817b13d42ed80b98a6221f2055c8151212114c05540b797f205ca055c617010d02a61df8218800f22dc00340a78f9e1dda04dc061008d025662d80cb08ed004e06987cf0025022e2f58709110a041a043c06519ba011c23d8060810b30342eb83d90a0d02066308c7280f7317c2f7407998be31ca005c00b0b8d019e278852a80cb343c2dc40639a1e16f2030cd0f0b59015e0d2813080ab036c06b404b892e237201cc03911bd010606982c2807b080446c403589fa1a1a018c0d111b100be05588d0803b0074238402d8e5e029a011c32d015d007605a83fa800f001c45a88e4802b157446a400791a6001c218802c800f10c401188d3005e2dbc536845d165a0a3420e872d002a2384471806b19ca001c4a6804f0a7a31e462a803d11a6008c17e8c5517f22534606802f16de29b422e8b2d051a1074396891b009e141c00a803509861abc471806b19ca001c19783bf0076236c310809711c214f463c80d1116a00c468784f505960a0c621840b122a087400e8299062e0e14077807902d6030a01ec0a9166e1804020832f077e00ec11682fd012e102c48a821d003a24fc1798317070a03bc03c803d0db901066218167116a343a01ec1e9018500d621888d3004625340178b6f14da117452b83b50b2a2cb459b8601009e13ec20e872d11c601ac672800711c2005429e8c7918aa00f419783bf05fa102c48a821d003a0cf418b8034807b310c0b388b51a1d00d61c280ef046500be218802317f2234c4a68c0d14da117456e80d309f610745968b370442246c0278507000e005446d862111aa1ab401784c311c60cbc068803109ea22d468788e10a7a31e42ef8c5519ca0b2c0c48c5511c60cbc26188db0c42025c29e8c7908161bac3dc8247048222d4687895103b630042ed82cb036e170c11b86b08063032c06487ef09d6220c1c58238805f008c469894d14da117456e80d309f610743e28a5707f608845a18b4d0aa6235400a87db116a177c62a8ce51a1e001c5fc8c0d1236013c28388db0a822d0c470853d18f22cb4068858f132e30042ed8c15059614645b781d4804710c44698023005b025c07d402791c60f5c094402396de00b43a388d3012e1f6c390800711c60cbc0118c43116a236c3108a6d08ba238400a853d009e25341bd84c902be02ec12e8b2d051a107439680270dca02a457d83b501a22bcc52b88810a8e1a041cf402d800e1f6c45a8023188629b422e88d311c2005429e8add01a613ec248841d0e5a009e6878c790bbe25346728c5501be059a011c8b50fb6001c47188db11a6245419785bf002a008c116830f004d008e3ed840b11c60cbc45a837511a6025c01186ea804f001c116832f122a0c5c04b82f30dd6102c10e815f04b609841b3835f067a00d44bf84ad0dba047414e81e90b0a03d2011c2f9012e08740af826106ce019c1af8389023a01741ee843b0fd601e405f401d843a102c32583bf067a1faa00ac8b50fb6001c46f840b11c60cbc1ba801d002a06041df80b8802b001c3ed88e3116a237c22c840b06ea007419788df08160efc10e8015127e0cf41b8820d0ed900763ed88df000e22d4471832f03ea236c2a08b4315ba206c27885c7038e235435685610dd61e2462a840b06ea343c17c8c4518f2238453680d309f606440bc8325003a22d400388df11c61f6c197840b06ea158400a86ea803b021c318824704820964672807d03b6017429f816706c20e2c31d401591be102c10e825f06c60962009c3110dc9001e02a843111a622dc0038055012e03ea003c0550862007447080070ac2004c00a824906f21c9c3754013803a236c0098014803b234c45b894c802b009c4708231000e22dc63c808d0062013c17e8bf911b622d468786210ac200bc29e88a10e8e33944698a6d08ba31545b7838315e622c44598afb002a2384046831d005e228426186af12ea0924062812703c21004053800f11060fac1e386fb0e0610d43b28763037e202c0e240158dca310c27d841d0e5a141c1cd85eb0045004e003802711c21ffc437802f063a02342f98127083e0784231822a800f001c3ed88b702ea234a003c055000e236c4698097116e1f6c07d400785fa08c445b88e111a61f6c62a803116de005457986c9104e22040038c4314ae0ec43a383b50dca13ec3e28a6d012a18842a08c79116a343c00988b31162009c0468c0d0a7a2284672804f00762cb42dd80b70b2e2cdc2e1801d0e5a175c5fc839b123617ac1418c5f18e222541aa848b063231b462d8c490d3e3054600890708e22b7c356859f114613e423a84e10246248c341805709be1152011cc0d0a7a2cb42dd8b370b8618046008c150d3e058a00ec88111421bf439086890e3a1f5c26087390999005617e8231116e238402a88d30fb6315452b83b100621d1c1da86e509f60adc2fd895909e214ac00a8b6f0e5a0c94471800718861f1453680950c4231e445a8d0f002622c460680270a7a2284672803b165a16ec05b80e90b86) (q (ReplayFast.packedGroup 6 0x17b44428617133a22d438488951292337406783d11976205462d8c49031e047c0458ce5034a130c3578439052a173c015878f101a046a015c187034a234435788df0986236c14a815d0b0e26740158001101a04f2015c18711c60cbc46d899d037a06ec46f88d10a9e054c01587b310e5013646a8add023a03fc0568cb708a6221430b8c550e1222544a48cdd019e0f4465d881518b631240c780b7020a250c2ff81e6808b31e4471845319ba315406785b108860f4201ecc0d168a236c52a8121038500ce013818711c6236c20d88b51225009e2188186804b234446f84c30d5e14f462189a3101a009418d878d18f202aa012c8d10d5e237c261858708720e4428f81588013234401988d50d6a061c47188db083608ec189806d07ae04cc0fc814500a60024028802500a201b446d88e307ae014c0c38009028a07e4078831304760cbc290802703760b8c026854f01c20b9417d8044804f238c4688187006608ec46d806d02660f5c46f805111b20cbc290841b03f2075c29b83990006237c18184c311aa1ad401383c110ea1034072803d069e0fac03f40278006237c26188d50d6a0ae406983eb018e0c1c2b4821f081a0a4c1a580e4804b064c19786bd004a14840dd838705c6153c172802703561722028c431030d0096471818707ae236c1978521070e04cc20d86bd0c9e07e40298193001208ec46881d700a214dc0388077004a06b42e4801504e501b646d818700da193c47180fb08a6236465b83b100662b7405a84fb0fea019c46a88d70a962bc40568073064a2d142fd8b4d11a21ad414f88df0a7a310c6648b6f0b6e00441cd82e314da2cb463c8c55116a020c42b887519ca036a041ccc911c6114c6218a5515ba02d446a854b076213ec3fa80ad00e6019c19288db168a17ec5a685b700220e6c46f853d0bd6221430b8187065e234415c893b055e05ec60186a50e1222544a48cdd019e0f4465d881518b6312434f817101062fe45ad87ff08da04fc0af406d8066235c468844501f62354189823b0d6a237c0c388e311b6106c46c84c306f2228407f844b116e1b641f5810f05c225042b488a90fee0284051821f03f6199413b820b00da01da07fc1a509f103ee21881868067061c09c80eb15e2038c0c388e301f622dc189823b18f222d446d81d111be14f46218cc9076223445b7855f0e5a03fc65b88d908a60cbc5968b37029206ec536804900220e6c01988df06020552019cce518aa022c1038bf900660a5a0a4c8db11c6061c07d88b5029904e6362818c81ff03ac57880e316de1cb41d8855f030e238c07d88b7062631e445a88db03a2237c29e8c431992234446c86af09860de44508bf90a0e0e6c0aa8ce501fe069402b84f9165a081c56f85ed00363124467889506aa018c40a8c5518b503fe46d80fb030e238c45b831311b2237c468823b116222cc0e8810f01fe0c1c48f410f860604e417040ff91a21abc46f84c3134622841be84ab0faa1f4437b880d0a52043c306896d0b3a121435081c9099603fc0a4858c82ab234446f84c30d5e08ec0c388e3047a10540aa81a50cd2205c17584390b0e0ee417f8159043e264448b40fb8862061a00dcc0102e229b45a288db14aa234405680fb0036250c0e5816a80932d145a6804911b506265828b07036606e20c3c95311b905de0bb88d082632fe452a8c010172305409880b682db0f1c22740d391be130c15c893b07d9016602c88d480ff22a4149404981a6152c0b6402791c604cc0298027009201fa07ec0f701f9032e06580c911f219dc36d8455051d004e00980ea830b06740fd4181877e0cc200dc01b020a263a05ecc0d017905ce355817282ff22841d2416f91ae2bcc0b74173855e0072020c0ad008100a61578028823f29b408f8af115be235452a88d102e6066c0b5415182a2235c357803f049e205a019c24d060200ca0bac1bd03760944357803f102d015623686bb10ea01520b9cadf14da2954578811f020a1692031c9090c3205cc23d827b00c505ce0768cdc82df1d1c2be40d3968a295456f80b5166e2d3446d88d5120e129c069827501aa1892082ca6d11a61b1c082416d94aa23440e780e882d7250c212817a82cf237c197841b060612020b2c69f0bb2088a0b1c8db099e1a042bd415f91be0fac0fd830112ad053e62a808a8257237c26187ff1196236c1608333063a04ac3798696829b0cbc16d412591b6087c37c86f303c204942d585350512071415886db071a21a443d8228828f19941ed4081932a020209dcc5500f504e605080a30cc903f607e80a8826b02ec189813881b72fe406d4131841e1a7a04dc09b128503d607a827481df236c0f0886d0b5614d2069c0d3166e29544688b4d120e0b6408480ee825b0a340334129999232dc6258c5b010222544a48cdd02ca0f4465d88150d1a174a091c8d10d6a237c25f824b02750476578811d11ad047e57888d711aa2b7c056811e8243187c1a4411f8bb21f2407d411d91aa2b742a5857c8233087c3294115831e3122083cc0d020d042e20f854d03f5031e1f580c6820f063c34f81870551041607e82a881f7295446885d90e3213bc17680d909ed03e62ec87c909dd016624e80590b3605fa07ac0fd033601a2079cc0d025a0c52077c4f709dd03b622988e2806b122401a40eb8762053a071c5050fe9) (ReplayFast.packedGroup 6 0x161c342814b055e0aa460186a518aa022a00ec8df063a236435786210986268c0bf808d1142200c3fb880d091e06140f0401b91ba237c46888d9098600040c388e30c421abc18e88b70d921404459801b065e008444f801d0f1e1e7c1bd84b106020fc401780bb072e07c407785ab0a5e1f0c42f86d102d9007646888df0002236431086c91166006c010889f113a00a40c388e306ca0cbc01888b7063a1abc00483b1165a0a34261802515ba039c2cb8b6f009606c43968a6d09fa315400e8ce50766218c42b88611276009a00ecb6f11c6114c65b8c7900021b2446c862111be150446884c3165a332425888df0a7a310c52a88d1181a02141cd808b015e0a0c483891b003a2fe427b87ff119500a646c80bf019615e433b402591b2237c010889f0822061c47188d10002006c1b2832f08a632dc01888b718f21b2418e86af0c4214f40048a5507622cb414684c3188633241df84a1055e2dbc0258a6d09fa004c62a859703621cb40148025165a29540098b3711b21804180402580220e6c01588d100021884357804b09fa061c471832f1166237c3648501063a130c62180af040e0c4c11d8175004900ae0458ce500d6109c4318861004d00a620888e306e9009e0f887050ae21dec10f8966804b2fe40498721025621d42368771118204943a0402191a2237c000801b006223643578621116e1b24280831d1102130c2a18587052a123c01a839703c21c1401080d509060c2c32e813506f5008646f88d909862164441401b91b2234435780010c42237c45b86c90a0231e4440853d00120ec4596812d051a310c0c38cc911c6235456f80b50b2e0dec2588c550176303400d841111420dd465b83ad000a114c19783bf064a0214057830107e212841cd807b0e120b040b187ef110a2254058861712922fe466e8c01019e305413183d08037061c46888df116e000436488d90c42006c2588c0d0d5e14041bd80bb18aa1e3c5968adf016a0ec4146859711aa22cc63c831d110214f4004812d0986310c66488e3074a150c2c385c301622fe41f985d707360084459888110ba22c401683c7129d008665b845316de1cb4458891b0506022c672806b10c60d1c44183c70dd9006e52a83b1165a0a3456f80b50b2e235400088b311be22dc63c88d90a7a00240968c43030e33244718027075a001419280110736006c20888a1113e227465b8453065e0efc2508b6f14da31542f588850c2e00a4384808b112a33944a4806b19ba2bc406783d11976205462d8c49005630340c781050152008407b82a90c1211bc40587d28037061c0138005000222cc36488d111be22dc18e88d90d5e1884440853d09860e9413585430b0e19f45b7803f14da22c400d8b43004a15944b6856b094a07fc2fa8143124612c2015c18711c623440a8823c80532dbc52a83b1165a0a3405a8597075a23642a088d1015e1a940ba8c0316860b0401440278012238c013841106e9009e5968adf016a2cdc00088b311a2237c45b86c9063a23643578621110214f426183a504d6150c2c3867d16de00fc53688b100362d0c30080250aca25b42b584a503fe17d40a1892309610096468818718aa310c52a83b1165a0a3456f80b50b2e1cb40d88011073617ac46a88d90d5e0004310850118f200242a088df0986332447187ff060e143c5fc8a831802081c2778709128622540b883551892316c40a806319ca01ac122886305ca02ec18988bb0a05008e08881168037197c330866307560fac25281a0801322d446e400191ba238446c83b111b6061c0138b2d025a0a345b781bb034a234446f84c30d5e006c47180f10012303429e8c43116e0004046837901fe015c5fc88d515be0c7c03580b519ca1fd41d68085017a008c2f68431004900060c38431030e236c47188df116e0cbc01588b5196e0c04621800911b6061c0138b6f14aa0ec446f801b034a06ec0008add016a157c596828d0fea0eb4042839b168a2cdc5a688e318aa114c07887eb18f2234426186af03f204cc29e841b1992161c0ae829500de00f40c388e3065e106c46f88d107ca12b448f800305fe00cc19c403d99ca022c057834d054624e4157827514d90096468837917f2300460a86af11be130c4d1880d114210e406287eb004a247c34f82ff01921122019c02f072d00060c388e3065e03c43f588d109861abc46d81330e360004180891f052a10e417f880d0b9e08fa015c18711c6114c65b801b004e002446f88b718f20ec4596828d16de303429e8c431992235456f800500d602d46728c550fea157c1d68085017a008c45a84310115009e47188db030e106c45a84311225006e0048c0d11be14f45a288db188633244718a5511a2235c57880eb11b207cc07186af098622dc63c802700660eb45b78b2d064a02145368b370736012401185ed116a013400488d711b2009c01988db11a2237c45b88b50a7a310c0758af101c607cc1d68325010a0e6c6068b6f14da2cb459b8049004617b40d28c7909861abc5a28cc900560de407f817f17f22b7c08f801b1892233c44a8355007a16d440a89090c320112015c18711b2009c46d88df11c60cbc18088d711b6061c0198b6f001223645968b4511a230345788a6d01d62cdc0248c4311c6009c46f88b718aa14f463c8cb71992114c07181f3075a0c94042839b0046))) (q (ReplayFast.packedGroup 6 0x3e431d89430116063c05c400f8002005c4718187065e003c0fa88da8007234446c86bb11c631544708187065e114c10e840b196e332409d808b110a319c63482d10036185c16787df0fc606a4482800303f617640ad894317f202dc1a48128801f2bcc013802915ba02b401283b111ae029c27d8187003a23642a0800d00ce05e419281a50002005c4718c5511c20cbc229821d081632dc66488d116de29b4171800f18f21b3c17a801f03ea33945968c0d010a2d0c30080bd0c7200540458c6718d214f400d87df0fc60b14001802303f500a600e818711c60cbc000821d0816005c1df8927120205840b4832f081611643a783730331009e00f8025030e001446b8a5507622bcc053801d11b215040bc8c0d0c7213ec0068067064a004405e80010816087446a83bf067a238c5968747065e03f456f801718aa23845b78a6d0552300c16680b9027600a45b788e308a600040c38cb7199229540de8b4301e6312c04083230c2e0b8c013402985c61fac4ba402791c6114c63c86cf19ca04a2012c001002e238c0c3832f12a1008e03e87988043000447181870426237446886af05ea05dc11d81af007e08bc05186bf11b5007e00088dd002e0c4c45b85c4803b005c000818711c6007446d841b003e25d44ce8912803f22dc46e401d803a220446e88e111a2236435780170002061c1e583830c421b2401f88b311620234382872b0a0205dc17a894b06f602ec08683c7018a01f4318401d91ba005c000818711c6235c45b8975048e00ac46e88b7030e005c000897504762dbc1d888d715e6029c27d88e3165a06c42cb872d010a2cdc60682470d9e339463c88b31162238446888d900462364468800111c6005c46e88b7030e25d446b8241048e0bd400e86651332077c097801f10e2167c1b2802100ba102c10e8459077e00e416383690ea202241b581f7033100860c380d10001007e471818711ba22dc00b800112ea091c00e866511ae09044cc81df18aa2dbc1d88af3014e13ec59685970e5a08ec0d8808511b22cdc0668601017a303431c8b430e8e29b42a086cf19ca31e44708cc915be05bc4a18c03031e007c09d802700ba00842a088d11892009418e8c448043020462d889506aa0084031402781a2061a011c8d515ba1b0425c8365015a119c6228059073631542f58023004e00a2015c8db01e200a64ce8146804f06f421e40239686180405b80aa803b23440008017030e0bd40118043003a2b7c1b28630803b2dbc1d888d715e6029c27d8001002e237445b8b2d0b2e1cb40c38975047606c40428247048223644708c790d9e33945368c550046076c05e8c0d0c7219a45a18043040a1d1c2a082f5199205bc4a18c03031e007c09d80250102316c44a835500c6007440a4025965a29544688c4918963114089808d024e023c5fc40238002061c06188e280432054205821d077e319c634864306d21d443ca401d8a7a18c200dc6bb05a201a42568467110d005e2188186802b234446e86af16de295405c8131031e026c159400f94aa01044684009907220c44324001830e10c4470800907622cb414688d111be236426180011886061c66488e30a7a006c46b8af3014e165c59b80150f1a31e400e8365196e114c19788dd16de06c43968a6d001e10443cf8301005e2d0c3008c55072e00441cd85eb110a185c00b818711c6234446f800106ca0cbc5798a55004e03f4155401795ba0bdc0568bf9040e1c24045889519ca25240ab8cdd181a033c05b8016801f23743c9878f11b21aec261826b052a11841cb848f101a10040078136803b237c00a878d18f2061c596801b11ae0ec457980a7166e0a342cb853d001204b400088d90a82310c66488e311aa2b7c3a3806b015a0d5c672819f064a2dbc483802500220e6c00e88a1196e114c0a7401d91b223440008a6d11be005446e88b30d5e18845b7878d1322006c57988d70a7a00242618587004219f40528397005a220c45886fb0e060f1c26684350ff2024200ac015116e237200ac8e311a2237c000801d06ca114c65b8b2d0036235c52a83b115e6029c59b828d0b2e14f400488d90a82310c6648c7900522b7405688dd16de00c40d8872d14da00545fc85070736008c1038c010bda221430b802b19ca055c6068c1518aa1c2444a894919ba033c1e88cbb102a316c624869f0c3e041a015ccc911c6114c65b8c7918aa022a011ca5511a2241c0b980e8802b234435d88df09861ffc17b80151196048c01181fa8053061c47188d111be000400e8365065e006c579853d001229541df88dd16de00c453680270556066c15780fd07d60464251402787622cb414688d715e6029c2cb872d0362061c471806b19ca1d1c63c88d111be00041b28453196e2cdc46c8541188633241ab85b700220e6c0128c550115009646b8747015e1a940e881dd1805007600e88b711b9007652a83b1165a0a3400d88d715e6029c2cb812d000223642a08b3711aa1d1c56f80ad06ae067c19288df0a7a002462181871992238c4688c7900d6339446e8b6f0b6e29b4008839b003a32dc229832f0042104407e82a918061a9462a808a8043238c2298cb7188629541d88b2d051a029c2cb800111b2150459b88d50e8e2b7c0568357033e04b419285b700220e6c46886af0c42061c0358ce518f2237c2618cc9074a) (q (ReplayFast.packedGroup 6 0x237c00486fd1142001c46b80210e42238439f8881003a0aec00f80350e72253a001c005000e2bc42828cc911c6315400a88df11c214f40108029001631e46218b6f196e008c229872d000602bc0078010800b001c46b8009004e238c39088e10e7e005446f8b6f005600942a5871911aa00142128907005a295c3ff816716861262016cb6f000e235c01580250a962354212890715be000459680de8057002400388d70e42238439f8015002e002439088df11ba001c57888d7000229b415b832b14ae2b7c3ff846d10ea042c06c85a1069a1b240188960802f001c57888d7000229b400b82b6804b2dbc59680248053001c57881f2804f1d9c46e402191a6009a00bc32b14ae005c56f400d855200340108ade804f000400585de804309c45a2401591ba1d9c31b8009002a238a00fc00711ae0024440870c80232214008401588160cbc00a88db000e235c00f88d2802322e4008401f91ba1b244408001012e102c0058621122a1e2447080bb003e0cbc471401f802a1ee434a86b1016100760608008802f0154004401386f20022008c6170026005c00880428013002400040118022018200cc0110041004e0088012802b25e4008c8b511b9001e000800711b9002e45b88dc8013002c17e8009047624a4469400b916e2372004c8d311c200f44718041049200240148245001600446218cc9181a236c313832f002a22d446e40158c6e14f401e88dd000e235c1608cb7012e0bf463c88db0d9218840278bf915e22dbc62a8b2d0206107439685071236131c442801d09821ac4340822507e201d42c34011812e0bf446e800711ae220446d86c90c4218dc45a88b111660dec22c88e10176108c160834702c61bd40c181fb0f1e1e4c244870301de0f1c4a5400b8052025c020824518f200241248cc911c600f446d88dd009e2fe40038af111ae2dbc31b82f306f6238462a80bb062e0b0429e808d070600b420e872d0a0e002c6068bf916de00f446e800715e2236c46b80090052010412282490c6e23840468383005a1074396891b009e141c07586c911020d1c29e82c1012e0dec18b80bb18aa22d447282f3116622844138c791992238c310854116862cb436a89070e92003c01b801900662b7c06e80390022236c6108c23019223e4482878100b61ac42a288a502f900461408011003e20542b7832f0b7e316c0c481648017310c26380150072310c5b78af111b6235c016841d0e5a03ac46e88b50c6e209c4408c0d0a822d0c0058bf9165a00cc36a8adf120e03743a4802f004e007c355802a802b237400388d711c214f462a8af1002900e666b8cd9072600fa019c8a111ae1b243108755111a00ca01bc82711ba1b2431088d50972228c0808032805322dc46e4009808201141228c7911be311446e800711ae22041248cc911c6303401e88db0d9218840278bf915e22dbc01480450082091c1228c7911be0c1462288dd000e235c44082491992238c01e88db0d92013c5fc8af116de18dc45a88e511c2315459682c1068e040c24e841d0e5a141c26380150076082410e83bf107e0024464832f058e102c31880390fd6257c3a8807d00be00dc3fd8852805332dc5968103083a1cb4283891b0c6e22d422c88e118aa108c160834702c61274014401596de2cb4081841d0e5a237445988b1116a18dc46d88271102303436486210a822d0c46a8add0a961ab445188710b3e137440d80dd0eee00942ec845f1046250c2fc81e306a20052022c8b711b9010602088d30c6e1322020c8b711b900f646e803d116a239201ec8e311ba010431b88b508360bf401e88d2808718dc0234041916e237201fc09719ae33641ca83dd065207ac0f4838e807b2394156891e8053131c442801c804f310c3968325010a131c05787090bb2250c01380ed005100d646f84c10fae1332019c1d903c100c62888224805f310c10387491886237c3848079012a050200eccb70b8621ac00e400f981a18e4007402d80361412015c7ef07a9009628a85b6803f2254484801e80231c24040853d0049003e606800f00220f643a44029912a316c1aa88150c2e24240434021981a000c2988020804f303408a40018002234a00fc355003d0096622847680472cb42cb4021898e005200ec2830039007e30c8086802b00541418709112a0d542c4847718b6205448486190026011c03080ed002d007630b8709002622540238949002e018200dc3b1014e03aa00bccdd01ad0056601850880273394032401189ea17aa007c0b30bd500362c7809880070c940424001800222d446e40018002061c4718017065e000c0fa88da8007234400e88d9001a1aec0078541004a0694000801711c631544708187065e114c2058cb7199229541d888dd16de02740258c790d9e25d4536809f004207d46728249048e0904596837b0f7230345a182c1051a04b405d81631102183c2a385c30e5a2fe41928085123613d400180250002005c471801d18aa23840c3832f08a6102c65b8cc914aa03f40c080130c76076c0458c010fd202e2001cadd01ce076c098800301ea022a006c01d11b2150452a83b1030e009456f80b502f2001427d800d0002238c46a8b2d025a0c94008832f0302102c07e800f002e31544708453196e332446e8b6f116e29b463c86cf04ea00840fa8ce5181a02f45a182c10c72) (ReplayFast.packedGroup 2 0x1800b00022534469400391b218dc0038af10036238400a80030026295c01088dd000e235c0048479000a2bc42828cc918aa237c29e8029001631e46218b6f000220bc011872d0032003c0848719002e250c4698a6d0f8a2cb4006400f802a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800084000008000000004004000000000000020084420000410000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800084000008000000004004000000000000020084420000410000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800084000008000000004004000000000000020084420000410000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 58, 77, 82, 86, 91, 101, 158, 170, 207, 230, 235, 251] 0x800084000008000000004004000000000000020084420000410000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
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
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
