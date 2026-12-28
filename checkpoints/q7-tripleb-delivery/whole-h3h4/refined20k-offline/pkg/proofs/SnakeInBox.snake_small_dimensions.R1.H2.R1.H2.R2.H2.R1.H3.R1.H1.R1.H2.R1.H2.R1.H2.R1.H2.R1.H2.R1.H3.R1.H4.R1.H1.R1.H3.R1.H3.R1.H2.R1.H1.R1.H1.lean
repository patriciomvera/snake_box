import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x18624c41803) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x11d88a)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x4e01c)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x12d8aa)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ea3cc59873)) (.fork (leaf 0x115195) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xdc5b124a)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xde1ac33863)) (.fork (leaf 0x1762b4558a3) (leaf 0x2bd))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x10fe18268)) (leaf 0x1ea3746a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1e23a4728c9)) (.fork (leaf 0x14224447889) (leaf 0x13866927e))) (.fork (.fork (leaf 0xb615429813) (leaf 0xcdd94242)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1422741081d)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x103e003fe)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17627c4d893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xe75c738c)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1be35c678c7)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x11be3026e)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 27 3 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 23 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e6394718c3)) (.fork (leaf 0x19a2b44688b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc658523e)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x12620c09803)) (.fork (leaf 0x1822844f821) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xfe5f525e)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b22644b889) (leaf 0x1458da))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xe0dba372)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x17a2ec4e89b)) (leaf 0x17a2b45288d)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x114e22442)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1da3345686d)) (.fork (leaf 0x1aa2644a893) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd55a3246)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xde19c27847)) (.fork (leaf 0x10d1a7) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x10a60d418)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023f47d8bd)) (.fork (leaf 0x17a2844e81d) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xeedd63aa)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0xb5d64234)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x13a844)) (leaf 0x1f63746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 6 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 22 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 28 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1be35c6789f)) (.fork (leaf 0x1922a444809) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xc2d7e23c)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x79072)) (.fork (leaf 0x1c22844f89d) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xfb5ef25c)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdedb624c)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x17e2bc4f88f)) (leaf 0x1622b4558a5)) (.fork (.fork (leaf 0x1021c436831) (leaf 0x111e1c436)) (leaf 0x1b23544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1a22c448889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xd1d9c244)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x107607262)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1422744d895) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xeadce252)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0xb1d5c2b6)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x11fe38270)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(prev h 27 7 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 31 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ca38c62865)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xe214427811) (leaf 0xc9d8c240)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xde13c1780f)) (.fork (leaf 0x15629451883) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1308b0)) (leaf 0x1de33c658c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x13e2744d893) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xe45c124e)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x1722dc5a8b3)) (leaf 0x1de2c4578a7)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x117e2826c)) (leaf 0x1ee37c6b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x2023c4778b1)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xd8daa248)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xba16c2a853)) (.fork (leaf 0x1722a452889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x10d613266)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x2023e460881)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xce19431843) (leaf 0x12c828)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0xb9d6c236)) (leaf 0x3603c0600b115c2a048030)) (.fork (.fork (leaf 0x2022043f879) (leaf 0x13b846)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 103 [101, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 14 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 29 5 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(inc h 11 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 2 6 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x15224444809) (leaf 0x12d653278))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xc0d7a2f2)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x6704e)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xf8dea25a)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xdd5b324a)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x2023f44087d)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x110e1a432)) (leaf 0x1ea3746c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1f23a4728a9)) (.fork (leaf 0x16224446889) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x122814)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xee19c1b827)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x105e04262)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x112a23)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1298a2)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ee3cc6b8d3)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x11de34270)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 27 5 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1d2394718a5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc214427849) (leaf 0xc7d8830e)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1322240c809)) (.fork (leaf 0x340380600a113826048020) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xff5f73ec)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1722844c889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xe2dbe37a)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0x17e2dc578a7)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1368bc)) (leaf 0x1b235c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x1aa25449815) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x124818)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xbe16c2784b)) (.fork (leaf 0x1622a453889) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x1338b6)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xf0dda256)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0xb7d68236)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0x125643484)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 22 5 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 14 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 18 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(prev h 33 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2023846e8d9)) (.fork (leaf 0x1962ac45883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc4581300)) (leaf 0x1161b3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x640a813024043084)) (.fork (leaf 0x14227c4c821) (leaf 0x14e86c))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xfc5f13e0)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e638c69873)) (.fork (leaf 0x110197) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xdfdb836e)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x17e2dc4f897)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x113e2043e)) (leaf 0x1aa3144a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1da394668ad)) (.fork (leaf 0x1a625449883) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x123816)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x20230440841)) (.fork (leaf 0x16e2bc548a7) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x10960b414)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x1ba2844e895) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xecdd2254)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0x11a804)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x121e3c272)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 5 6 (by decide))⟩,(bitC h 24 1 4 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(prev h 28 4 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 32 4 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xcbd9031e)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xea1541a815)) (.fork (leaf 0x1c629c51883) (leaf 0x1518f2))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x102dfe260)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1762744d893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xe65c5250)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f63cc5d8b3)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x1378be)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x12589a)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x20238440861)) (.fork (leaf 0x1d22e454889) (leaf 0x2b5))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x10e615266)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x5)) (.fork (leaf 0x17e2844f897) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xd619431823) (leaf 0xf4de2258)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0xbcd722e2)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x12964b276)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 23 5 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 15 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 19 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c237c6b89f)) (.fork (leaf 0x10ea1b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xda14426845) (leaf 0xbfd782ee)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x5b036)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xf7de825a)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1f63dc798d3)) (.fork (leaf 0x16e2644b893) (leaf 0x145683504))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xdcdb224a)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023c440871)) (.fork (leaf 0x1762b45582b) (leaf 0x63e))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x110619430)) (leaf 0x1aa34c62855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e23a472869)) (.fork (leaf 0x1a224447889) (leaf 0x140850))) (.fork (.fork (leaf 0xe615429843) (leaf 0xced96242)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x7e0dc17827)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1528f4))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1318b2)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17627c4d88b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xe7dc838e)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x10c145) (leaf 0x1b235c6a8d3)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x138840)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(conC h 6 (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(finish h)⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 27 4 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e639471863)) (.fork (leaf 0x19a2744888d) (leaf 0x133e604be))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc758723e)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x18620c21803)) (.fork (leaf 0x1422744c821) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xfedf63ea)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1722644a889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xe25bd24e)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f636c5d89b)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x115623444)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1aa2744a893) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd5da4346)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xba16c2684b)) (.fork (leaf 0x1171a7) (leaf 0x15687c))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x10ae0e41a)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17a2744a88d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x12b8a6)) (leaf 0x19e31c61847))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xb6d66234)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x124e42274)) (leaf 0x1f637c6d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 22 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 28 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 33 3 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1be33c4f85f)) (.fork (leaf 0x13623445883) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xc357f2fc)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x610a212422843084)) (.fork (leaf 0x1822844f899) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xfbdf025c)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f63cc69873)) (.fork (leaf 0x16e27c4b817) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xdf5b736c)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1de33c5788f)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x11361f26a)) (leaf 0x1ba3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x12e25449883) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xd259d338)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1722d41c835)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1548f8))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x108e0a264)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1ba2744d895) (leaf 0x1498e2))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x12a824)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xb2d5e2ba)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x1398c2)) (leaf 0x1f23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(inc h 28 3 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19e27c4788b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xcad8e240)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xba1540e815)) (.fork (leaf 0x1c629451883) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1025fd260)) (leaf 0x1de37c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x1288a0)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3cc5a8b3)) (leaf 0x1de2c45782f)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x118e2a26c)) (leaf 0x1ae31c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x2023c4748b1)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xd9dac248)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xee1cc2b853)) (.fork (leaf 0x1722c454889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x10de14266)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2023c460881)) (.fork (leaf 0x14227c4d88f) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xf3de0258)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0xbbd702de)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x2022043c871) (leaf 0x128649276)) (leaf 0x1c23746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [101, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(inc h 29 7 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 11 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 64 [60, 56, 128] (by decide)),(inc h 34 3 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1be36c6789f)) (.fork (leaf 0x15226444809) (leaf 0x13d84a))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x11e80c)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x72064)) (.fork (leaf 0x14227c4e891) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x12e82c)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16e27c4b893) (leaf 0x146685508))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12681c)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ba3344e88d)) (leaf 0x3543a85d0ae1562884502a)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x11161b434)) (leaf 0x1ba3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d239464869)) (.fork (leaf 0x16228448889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xd0d9a244)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x106605262)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1b62ec4d893) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xe9dcc252)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0xb0d5a2b2)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x11ee36270)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(low h 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(prev h 27 6 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1da394718c5)) (.fork (leaf 0x15e27c4888f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x120810)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x19222424809)) (.fork (leaf 0x1121a1) (leaf 0x150870))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1005f93f0)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b22e44c889) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe3dc024e)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x17a2ec568ab)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x11762726c)) (leaf 0x1b235c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1181ef)) (.fork (leaf 0x1aa2744c895) (leaf 0x1428d4))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xd7da8248)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d22a453889) (leaf 0x15787e))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x10ce12266)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023fc60881)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xf1ddc256)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb8d6a236)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x126645274)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(bitC h 15 1 2 (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 22 7 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 14 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(inc h 29 4 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 11 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 33 6 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023846c8a1)) (.fork (leaf 0x15a2744688b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11f80e)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c22844f891) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xd219422825) (leaf 0x12f82e)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e634c59873)) (.fork (leaf 0x1422644b889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe05b9370)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ee35c5b897)) (leaf 0x17a2c45688d)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x114621440)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1da3945686d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xd45a1246)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xea1942a845)) (.fork (leaf 0x16e2bc53827) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x109e0c416)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x10f1fb)) (.fork (leaf 0x1422744681d) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xeddd4254)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0xb4d62234)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x122e3e272)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 28 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(inc h 32 6 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19e27c4780f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x121892)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xba16c0e81b)) (.fork (leaf 0x1c62cc51883) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1035ff260)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762744d88b) (leaf 0x1478de))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xe6dc6250)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1da394668c5)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x11ae2e26e)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1f63d4798e3)) (.fork (leaf 0x10f195) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xdbdb024a)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xda1ac32863)) (.fork (leaf 0x1762bc568ab) (leaf 0x2b9))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x134838)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xf5de4258)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbdd742e6)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x12a64d276)) (leaf 0x1fa3746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 23 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 15 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 34 7 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x10e1dd)) (.fork (leaf 0x18628c41803) (leaf 0x12be50278))) (.fork (.fork (leaf 0xba14426845) (leaf 0xbf57723a)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x5702e)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xf75e725a)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f63dc798e3)) (.fork (leaf 0x13e2644b893) (leaf 0x145683286))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xdc5b1360)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xee1cc33863)) (.fork (leaf 0x1762b45588b) (leaf 0x2bf))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x110619268)) (leaf 0x1ba35469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16224447889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xce595242)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xea1941a825)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x152874))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x131832)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1b627c4d893) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xe7dc8250)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x105145) (leaf 0x1a233c668cb)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x11c63126e)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 27 4 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 2 (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e6394718a3)) (.fork (leaf 0x15a2744888d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc6d8623e)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x14620c11803)) (.fork (leaf 0x1c22844f821) (leaf 0x14f86e))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xfedf625e)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1422644a889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x12781e)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x17e2ec4f89b)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11562326a)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1e23bc678af)) (.fork (leaf 0x16a2744a893) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd5da4246)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xee19c2b847)) (.fork (leaf 0x1101a7) (leaf 0x185703604))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x10ae0e264)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ba2844e81d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x12b826)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0xb6565234)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x106a0b) (leaf 0x13a8c4)) (leaf 0x1be36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 22 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 28 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(pinD h 33 1 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fe37c6789f)) (.fork (leaf 0x11e23445883) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xc357f23c)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x2102202402803004)) (.fork (leaf 0x14227c4e821) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xfb5ef3dc)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x148689288))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdf5b724c)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1be33c4f88f)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13583a)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e23b4728ad)) (.fork (leaf 0x340580a012223846010) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xd1d9c336)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ca2b452825) (leaf 0x154878))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x1328b4)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x17a2744d895) (leaf 0x149862))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xeb5cf252)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0xb255d2b8)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0x139842)) (leaf 0x1c23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x15e27c4788b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xca58d240)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x7a0d40e815)) (.fork (leaf 0x16629451883) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x101dfc260)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17627c4e89b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x128820)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x17a2ec5a8b3)) (leaf 0x1622bc5382f)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x11862926c)) (leaf 0x1ee35c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x2023c4748d1)) (.fork (leaf 0x1aa2744a815) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xd95ab248)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xbe16c2b853)) (.fork (leaf 0x1d22a452889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x10d613424)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023c470881)) (.fork (leaf 0x14227c4d897) (leaf 0x160eba296))) (.fork (.fork (leaf 0xce19431823) (leaf 0x12c8a8)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0xba56d236)) (leaf 0x10e1b1)) (.fork (.fork (leaf 0x2022043e879) (leaf 0x13b8c6)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 29 6 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 11 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 2 7 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19224444809) (leaf 0x12de54278))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xc157b2f4)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x6a054)) (.fork (leaf 0x14227c4e899) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xf95eb25a)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x146685286))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xdd5b3364)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2023fc4087f)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x11161b268)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1f23a472869)) (.fork (leaf 0x1a224446889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x122894)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0xde1ac1782b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x153876))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x105e04406)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17627c4d81b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xe95cb252)) (leaf 0x19a31461845))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ea3cc728e3)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x11e635270)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 27 6 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d239471865)) (.fork (leaf 0x19a2b44680d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe214427849) (leaf 0xc8589310)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x15222414809)) (.fork (leaf 0x1101a1) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xffdf83ee)) (leaf 0x1de37c688cf)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b22844c889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xe35bf24e)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1622bc568ab)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x116e2626c)) (leaf 0x1ee3646b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x10d1ef)) (.fork (leaf 0x16a2744c895) (leaf 0x142854))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x124898)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xde1ac2784b)) (.fork (leaf 0x1722a453889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x10c611266)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xf15db256)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0xb8569236)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1021f43685d) (leaf 0x125e44274)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 22 6 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 14 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(inc h 29 3 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 62 [64, 54, 46] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2023846e8a1)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc4d82302)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822844f891) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xfcdf225c)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e638c59873)) (.fork (leaf 0x13225c4a889) (leaf 0x14968b514))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xe05b924c)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1be35c4f897)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x11462126a)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1da3946686d)) (.fork (leaf 0x1a626c49883) (leaf 0x141852))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x123896)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xda19426845)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15587a))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x109e0c264)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x10ea1b)) (.fork (leaf 0x1422744a81d) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xed5d3254)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0xb4561234)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x12263d272)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 5 7 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 21 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 28 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(inc h 32 5 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x15e27c4780f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xae15429813) (leaf 0x121812)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xee15c1b817)) (.fork (leaf 0x1c62ac51883) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x102dfe3fa)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b62744d893) (leaf 0x14785e))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xe65c5388)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1ba354668c5)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x11a62d26e)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ee3d479873)) (.fork (leaf 0x10e195) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xdb5af24a)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xd219c32863)) (.fork (leaf 0x15e2b4558a3) (leaf 0x2b7))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x10e615428)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x85)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xf55e3258)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x19616c2784b) (leaf 0xbd5732e4)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x129e4c276)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 23 5 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 15 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 101] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 34 6 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c237c6789f)) (.fork (leaf 0x13224444809) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xc05792f0)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x5d03a)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xf85e925a)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1f63dc79873)) (.fork (leaf 0x16e27c4c897) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xdcdb2362)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023e440879)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x110e1a268)) (leaf 0x1ea35469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14224446889) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe615429813) (leaf 0xcf597242)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xde19c17827)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x105603262)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x148860))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x129822)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea3cc6a8d3)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0x1ea1d432835) (leaf 0x1388c0)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 27 5 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 24 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1da3a4728e3)) (.fork (leaf 0x19a2b44888d) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc758730c)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x12222408809)) (.fork (leaf 0x14227448821) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xff5f725e)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b22644a889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xe2dbe24e)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x1da394568a5)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13683c)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1de33c5786f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd65a5348)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xda1ac2684b)) (.fork (leaf 0x15229c52889) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x133836)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xf05d9256)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11b806)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x125643274)) (leaf 0x1f636c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 22 5 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 18 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 33 4 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x116a2b)) (.fork (leaf 0x19626c45883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xc3d802fe)) (leaf 0x3642e85b0b416628849032))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2402803004003004)) (.fork (leaf 0x1c22844f899) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xfbdf03de)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f63cc59873)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdfdb824c)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ba3544e895)) (leaf 0x1da2f4568ab)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x113e2026a)) (leaf 0x1ea35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13625449883) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xd2d9e33a)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1722dc1c837)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x10960b264)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x17a2844e895) (leaf 0x159eac292))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12a8a4)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0xb355f2bc)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0x12163b272)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 5 5 (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 28 4 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(inc h 32 3 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19e2bc4788b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xae15429843) (leaf 0xcb58f240)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x13a2540e815)) (.fork (leaf 0x15629c51883) (leaf 0x151872))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1025fd3f8)) (leaf 0x1de33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ea3cc72875)) (.fork (leaf 0x13e2744d81b) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xe5dc4250)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x1ee3cc5b8b3)) (leaf 0x1de2bc5382f)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x13783e)) (leaf 0x1ee35c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x14267d284))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x12581a)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1b235c2c857)) (.fork (leaf 0x1d22c454889) (leaf 0x2b3))) (.fork (.fork (leaf 0x10616d) (leaf 0x10de14426)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x20238460881)) (.fork (leaf 0x17e2844f89b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xd619431843) (leaf 0xf45e1258)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0xbc5712e0)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x2022043c861) (leaf 0x128e4a276)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 23 4 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 15 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(bitC h 53 0 2 (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 64 [60, 48, 128] (by decide)),(inc h 34 4 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19226444809) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xda17426845) (leaf 0x11e88c)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x7506a)) (.fork (leaf 0x1822844f89d) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xfadee25c)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ae27c4b893) (leaf 0x144858))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12689c)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1da3345688d)) (leaf 0x10d1ab)) (.fork (.fork (leaf 0x1021c436869) (leaf 0x111e1c268)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1d239454869)) (.fork (leaf 0x1a228448889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xd159b244)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x720dc1a833)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x106e06262)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x2023e4748b9)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xea5cd252)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xb155b2b4)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x11f637270)) (leaf 0x1c23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 21 3 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(bitC h 20 1 0 (by decide))⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(inc h 27 7 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ca38c628a5)) (.fork (leaf 0x19e27c4888f) (leaf 0x13f84e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x120890)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xba1340e80d)) (.fork (leaf 0x14e29451883) (leaf 0x1508f0))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x130830)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14685c))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xe3dc037e)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x17e2ec578ab)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x11762744c)) (leaf 0x1be35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x2023c4778e9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14167b284))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xd85a9248)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xb215c2a853)) (.fork (leaf 0x1622a452889) (leaf 0x1578fe))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x10ce12422)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x2023f478881)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xf25dd256)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0xb956b236)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x126e46274)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 14 6 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 29 4 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 11 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 33 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19a2744688b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11f88e)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x11620c05803)) (.fork (leaf 0x14227c48821) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x12f8ae)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1722644b889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xe0dba24c)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x14227c4e89b)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x114e2226a)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16a2644a893) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd4da2246)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xbe15c27847)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x10a60d264)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x110a1f)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14a864))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xee5d53a8)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0xb5563234)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x12363f272)) (leaf 0x1be3746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 28 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(inc h 32 7 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x12223c46889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xcd593242)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x13a26c0e81b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1035ff3fc)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xe6dc638a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1ea3946a8c5)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x11b62f26e)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1f63d479873)) (.fork (leaf 0x111195) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xdbdb035e)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xea1cc32863)) (.fork (leaf 0x15e2b45588b) (leaf 0x2bb))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x1348b8)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x87)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14c868))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x12d82a)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0x11d80a)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x13c848)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 23 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 15 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11dc3d0849b8f820db224cc4ef12010f4e1e883d30c69125e4aa8620892b0f541cf4481904a243223cc743121111de485879d06361e82239c24708d3090411e8360848f07b41fd4245848e09141b0445b844608941b444599aea36121e1c3c317bd115e1e18bdc88ab0f0c5ed445187862f62227c3c317ad0ece1d98afc889b0ecc57d444b87662be2224c3b315ed111e1d98af481e303c4577444581e22bb2221c0f115d511060788ae8887f03c457343b987722b4a20cc3b915a1105e1dc8ace882b0ee4566441387722b2a208c00b1585103e1f68a72881b0fb4538440b87da29ba204c3ed14d9101e0c88a5087cf0f9c520440387ce28fa1f4c3e914650fc61f48a30877f288c1f883bf142910061f88a1087ff23ec23c43fd91f611da0dfc8f9037d06f647c81bc809323f402443fb85a60b121fcc9030b8a26542e143f7849a0d821fac90906fe0fae0e9821487cb17242a585aa878f146c28e891c87872f4c0008bd4822b045448143bb9492292c03fc47300fe242a043c495010e24121dccac706fa2b22078cae315ca03be077855d01e22412077c0ef12050ece578838f15e50ec655a8ab3151a2504547400b80162a8c558400b87ea0ee41f68a75078a299c1f58a5707ce291c1f283b307760f0c1e383b10016360c6c089d68017002c4f243b1876227ca1e3c3c713f90f0e1e18a0a87770eec50d43b3876628aa1f2c3e514710ee61f683c503220f9c1f48a89151629e45398a6314ca296c5298a4114660fdc1df83b9142628545078a03032e28021fbca2309f6287a1fac3ed078a064454f8aa1151a2a3c1f98a8514e629945288a49126e292a1f9ca8f151a29dc49f8a7887e30fc44ff836f14010fc61dc8a0287db29a41c28a6a878b06441f58a5483230fb41f883c5077e0ee45128a27143e284c50a8a0f1406064450043f187d228d21f6c3e714850fae1f583e907ca28da1f5c3e714890fa65168003145d0f9e51d837114790f961d983c514510ece1dd83b314310eee1e183bb14110f0e1e383c313f50f1e1e383e51b0235fc4ea43e58016278a1e3c3b113e10f161d983bf142d0ece1dd83b3140d0eee1e183bb13f10f0e1e183c51afe35f44e943c5801627821e1c3b113dd0efe1d983b914090ece1dd83b313ed0eee1dd83bf1afa35ec4e843bf8016277a1ddc3b113d90ee61d989f507720eec6bc8d7713990eee00589da87730ec44f443b387660ee46bd8d79139d0ee600589dc876727ac1d8c8fd13cd002e47c89d8801300244c5800a875f00244c4800a872f00244c3800a872700244c2800a872300244bc800a800f00244ac800a800b00144968006871f00144958006870b0014494800680070014493800680030004492800286fb0004491800286e30004490800286df000448f800286db23fc47d891886d323f447c891686cf23ec47f891486c323e447e891286b3002c47b800886af002c47a80088697002c47980088693002c4788008868f002c4768008868b23a4005434391ce002a199c8e100150cc6468800a865f2334005432d9196002a195c87100150ca6437800a864f207400543259036002a191c6f7000d0c8637a8006863f1bcc003431d8de2001a18dc6ef000d0c663768006862f1bac00343158d7a000a189c6b700050c46358800a861f1ab4005430d8d56002a183c579000d0c162bb800685f715d400342f98ae6001a17bc571000d0bd62b7800685e715b400342f18ad6001a177c569000d0bb62b3800685d714f400142d98a66000a154c53100050a96256800684db12ac003426b8952001a131c4a7000d096e252800684a7128c00342518942001a11dc49f000d07c624e800683cf126c00341e388b6000a0f0c4590005077e22b800283bb115400141db88a2001a0ecc44f000d075e22680068383112c00341b98892001a0dbc447000d06d622280068363110c00341af8882001a0d4c43f000d069e20c8002834b105c0014197882a000a0c8c413000505de0038411000905d6003840f000905ce003840d000905b6003840b000905a600384090009059e00384070009056e00184030001054e00184010001052e00183ff0001051e00183fd0001051600183fb0001050e00183f90001045e1f5800882270fa4004411187ca0022082c3910011040e1c7800882030bac00440ff83c6001207ec1e1000903ee0ef800481f3077400240f783b6001207ac1d9000903ce0eb800481bb06a400040db834e000206cc1a50001034e081800481a3040400240c981fe0012061c0fd000902c607d8004815303e4002409b81ee001204cc0f50009025e0798004812b0344000409381360012048c0990009023e04b8004811b0254002408b81220012044c08f000901ae046800480d3022c002406781120012032c06b0001018e034800080c3019c000405f80ca000202ec0610001016e02f800480b30174002405780b2001202ac0570009014e02a800480a3014c002404f80a20012026c04f000900c60268004805f00c4000402d805e0002015c02d000100a60158000804f00a40004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x22cc48646af877a06340b046ab826601b234bc1890262035c0b2468186160c241b0465192120ba410f46238eae1d741b6461f92161b5c3f5876b116617e230bc90b0f4226fc3d141f18a0207c427e45f98f3a242a2f7c835121917a60c48180813305e40bf80990bc7062c1b445bb8d061a1c48082dd00f602d22c7c7d70fba0db22c6c311064e24720b1c15f1266058a2bac5bb120515b619f8947067115a61ea86168a73119427445378bd217bc48e45318efe14e226bc9070b02184c33544818e060d9a01cc9070d0600e223dc37f0ad11016483869b0c1619ba1fec6830cd501563e687c906d900e6483857d09661a7c2f340378d92243201ac945023500a6328891c804b00dc01a80570072000c0148023004a0dbc2408055122215d431183fd0a6e187c48343fd8052009c02a89110c56240a10cc4ab0e3d077610c890880ab015401184810052015c0ee853685ef2cd45a442ed96fa063c5bf41dd806a00e401284810052240401b856d0dd615bc001836f0ac6187c48340558ac6240c24080570052008c1fe8055004e00940118035120200e41b78029000600dc24084d70da6241420282ed03ba266417b8683120d101601c8025005200d4240853087fb1a0448742f780fe24140b9856d05ea0ff44db856d120e1a5c35782f687fb1bd4305860f0bf2166c29783fd08f610142c7858c8aef20343f442f78d76242a176c6cb05da0bdc2bb86ab0bc51b2e34189068ad3074c11044d7920600940118481005200d4480803700ae00e400184d70d06241a2a0c9930a0d135e26b8681121d135e480856d0ade181c2a086bb09ae242c367836c890300dc01a89010072000c0148025090215d436586ef0ad20bd42be89068ad315d42b482e312111bbe01384810052244431589028db7241c2be86728caf243c17e837f0dd918ee3d2890a8c57243c17e862587021bb22b4c901122215a4312850b0d3a241a312c60706da1b44486454192021bf425a871f09d6142c255431386260c5438e4481806e00d44808057007200a4011802506de1b6c48284810c4a158c2a0863b0ac61a9c4b986430c56123430383670d92243231dc90912be18ec48745418b9215ec2a085a88c4b120436d8037006a240401c80030052009431282e31211189648286a712e6190c31584870ac6195a2dcc8c10b7112062b18481120d178e481811f128e0462240c9030db6241401a8025120200e401b802700521a0c305869b05c625cc315869d0a1e144431286310dea243c46088c307020d6c240890d0a9a168c41d85e30ddd189648086250d360ba42598003121225cc374862b06da181c368890c8c4b25cc31246f5920a0bb417b86368de71604378c5470a7d1bbe457891c8db71b6c17189088ddb0d6c48746e983ce094c28146e79a5a0e4c69746db804a00d448086eb0db600dc01c80290dce000c48389010ac60ba421c869f09661ba42be82f512e618ac32b46e78dce241a375c683120d1ba60f382530a111b9e01a8039005200944b986248db7015401380230da51b6664782a319211b4e48180ed02360e0448746cb8d06241a360c8c1118615c235ec8a3137222a230fc9010ada1a0c2be86af05ea242c30f86bb858e25c416146b998d231ea35bccc707223322356cd4f0d591ad612582c28d630bf41cf46398c722412357c6830c0e14bc367846d08ca0d9c1b6858105e9135e480825308da13ac48584b509ad1a5e48384bf11ae19ba340c9090712086226bc2350585134e26984d70d2e1a021cbc3971ab11ab61cb8d568d571a9448342e9902a0ba448443a7874e25441cf46a9863a0c8438d469d92021a0c25984ea8d2f2644282468189a6135c28146578c0e0db4368890c89b31b6c48642f58b4e0bd42d242f785f60bdc2d144d589aa13642814643902a10e42e1463b92120dfc10d46238c462402258c4b108b918c618282f90b4506fe48686db037d18ae3ff87ef05891896480851d0b2e1ffc16246238ad2165c483461f897e1bf4275871f04a612aa1d1c3b5074518762e585cf1239186e433835a8c331d1c4ca87448c2f04d41d446078e3a270c38d43979aa60e5c6aa45318a622402176c2ed05de168a2f5c6150c260d9a2bcc77b0af1179e33689b90ce5170e27e899f09fd16e6461891c8b37184430783668adf15bc480459792021a0c25984e88b2725cc16241e383c60d9a2b4c7ef0ad114c648386830a6115e63bc8366823f047c4814577920a18e44db86308aeb216448645738b7626ac2de45718e961d3448e456f89d2267c273456d8ffe1fbc163456b8b4a26ac2d145698ff21ffc485823f0589159e191836c8acb242439f89c30e79147648086830a39158e42c890c8ac308d4165455f8dae22cc41a455d934e157224ec49d121515762a383670df61b2438e45538676258c19e453d8b2e167c1fc453b8d3e19b229cc77d06cd14de484821d12c2086210ec21d121114d630589108a67154c48645318a3a240416384b30ffe13a2297c6fb0d8e1c7228ec9010fde12fc274451b92120db425586e10e8913ee48180ed0702045227bc4270b9a16b2277c905118a18ba276c0ed0669137e150829d06d1046608c8902895b195c255c74f0e920db2254c4270e9e1c82253c4ed1201129617e84a387a20e7a24dc7bd0935128616b82c5093f095c12c8360893b) (ReplayFast.packedGroup 6 0x331222bc6b719a1115622a878d1985115635b8cce88a311443c68cbe88a31adc665444b889611443b48bfc88a31e6c605444b8f2e3062224c44908961da45fd444b8f363022224c797182d110e22184490ed22fe2224c79b180d110e3cb8c1488831104221876917ed110e3cd8c0488831e5c60943c3878611044018bc288831e8c5e8441588ae10544018bc0882b1e8c5e7440988aa10244018bbe88131e8c5e6440388a2100c4018bbc88071e8c5e544018802112c1f48add088510062c28b0687e30fc42248441082a2b6a1f8c58516090eee20485270776100c1f884010f69227e69183831a49180e41185490c0614fa06ac37d020e039c06a47cd991e324439887cc8f4b0b543d2446185aa242c45987a488bb0dc4230845c8eab242c3e7875480db0dc4037806c911b241c34f87c691130f3c3df487d85d21f7c1644877920e235c3e346f186fa1bc2355c3710d5514e648084b90a7112561b884b084ab244412a849490eb244445a882111411296252891086b70d6c48746b38526258c14a409180d2024414844eb920213ac4cb84988c33186448445e78bce241a04ec385013916fe2df89028b8b171448143a5874a24421cfc39f122118de31b89048c6718cc48246358c6a2412003c0070d6517062e0890284c3098448546bf80021afa1c9c39310ed20de41b890c8df3001437c40b981722402274c4e91201139e273890090e713ac480466f8cde241a335c66b120d12be1c284ae8f3f1e7c48541ab800206aa3d0c7a11215114e0018452903f0e4440f47478e8e24223a2c74512111d063a0890890e30df406a425f84be242a132c265121509a6134890a84cf099c485486f86e201b2059c0b3120102f605e8900816b02d448040b7816e240205dc0bb120100ce1b780328237046c481436386c6243a1aec35d121d0d7e1af890e8a7f0df429f417d82fa24120bfc17f120905ee0bd8904830306044824217842e24221b2c365121d20e641c890c907720ec486483d907a24321d7c3af11c9087e10f8908842b0854484486d91462442433c8a71221217644f89108ce319c448348339066243242ac8a9122120d645289108ce7228448843a187422442336c37108b9105e3398906881719b448343ef8cd2241a004c00907dd0ede4868859076e17ba1f4c41708162af455f83b107d2102c55e8ab30a262ad21f4c90115462a9c54983e9014729dc0518a7888172a8c2054055991e01546484831920e19ac4d7866e89af241c34184d683fb07d40fe836087670f6c07683b290570b6c3f582c6904b240c08380e702291a7648084290d39174646b82c28abf2cbc2e88b30886f157c486441b86de1bfc21b841a903b1f443ec891c90370d8c48747b58f6a2882205c40b15551e163c28d4890331e146a343bb87762932293c52714b91e7648586d70ff61e722dec5bd12051e9648582db0ebb1b5c3d24227988a089c623424186e209043ae464596fa19145bf4817991e1f0c648464b96fa192c5bf4815920610e44318574901f240c34f842d0b89200e5dc83c5176d20065c58b8d16fa2dfc5b8895716d11f6e6228751188d1f363e9891c8c5f18bc48247cb858624f416647c98d3e19a23e3c4c90cd11f1633e866a8f7f074c19f47bd81da0cf23ddc49f07511d9e48783010e870e041ad471789561d0c1b6411d823a240a352c0eb01d2241434c890289e708d416444ef85922594161435b86c6259c1ad44d18ec61d9c251c4a31221104648080bd125e02e2206c3db02f1101e482818703010fce482849309dd0fb6210871c878b1a9448343b9892613f21d3c3a712210ab615687c31215086e10d890887670e2c38b423386de106a0c8c29f0536246a078cc450466311a005c7bb0f7a0ecc07883e715c20ee42068407001606441e283ed15862b141f9841114f229dc55a8ab31492292c05284d1120110465288a65082229e455a84f314b510465398a6114e22a1c54d8aa31559101e2038a8108220ec454b440d88220ec42068a9b155e002c56247bd8b0a2c2a3ddcb0d163510662c28b0887cf10643dd840b155e0f9c2068a9c8f772b042058aa31555102e1f38a99152e0fcc1f4c3bf14f90f9e1df840715050efe20587bb0f7a0f9c1f487b5077d1ef61dd8a4e8f77149c52f47b58f6a287421e8a1e8f6b24243da8a1f087628723dac903143e011c50e47a3978a001c5e3479b97fe00146004797981a1e5c60681fb181d1e5e4848701181d1e3665d82e919791e264868d1b10b634623c2c90d1a8a0edc6a1476d9aca0ebc6b3440f9ada00246b7440d880e2a1c2078527078a298a203c40d0eda0eec203476d8a4e29821ddca490776240403e8a4a8b0b2bfc483858516011da65f981d517e105e60bc89048a4f29640438a5a8a4b2acc55a85270a4a0db23aec07300d91d5e3f784290e061c723aac6d50f491d0e36787248e7f1fdc3f9891c89f313e4253473d99fe0d34680473b921619744e387a28e67094413684fe8cb3196c32c85708cbb1e6c48542ef920615d417785be8cb7196c32e84aa8133241404c808306d117a648280e50bd11cc66478c910db21f6c485472d9222227c4e388a687ef09241fb418383062412393c3b712191c6634f84fc8e2f074c19a46f78b0a241a1dbc8b7076e2442377c50103e21bae286836c8da704c409983608d97))) (q (q (ReplayFast.packedGroup 6 0xefc1d883f088b310ac21480b48777116421583ba8bcb308c61c40b9965e17945984091891a0d9a029c0b9016a02440298368942f33fc4278d00942b02e402980b49427323c1558c9092ef0f6c0e9828d12ee0a62508cce519e9283e5a98b5a8ca72df43298b7e8b1f323c2c78c90941b0a9412d87a0818f031c1b442f18c6a0bc43174a0b8c76098c2fc4a0983a20cd2503c6c70d7d28160fc81f306c127064848741138211e2430c42710c22772501cbe109b22f8a16fccaf05be32c2500c6d7107d27fe462849307e60bc431a49e991e2245c4798ca711ea11544f449fd86da1c5c36789fb931e1c8a30dc90905d210e43a045bd920617242e285bd0dee186a199c30f066624724fccab51566031606280cb06d114fe29f836693ef07442b649f586da126c37087b893e7321c64c49f1836e06a427f49ef85aa0b124f6c6d10e4106e62d281b90b5527ae42c84a893d323f466d89e519d2279e67b8d06855b0ab41b449e5918e1e341cb88bb08021ab422241d9836a076427f46418c820db24f1c0ef0669278616489690589277e5ad8b709283250448749dd8e3e26ec39049db8c8218d24ecc42106cd275e370836c93ab2044249843909f9274e231866c93a317bc17c883c8c6f0c1c1798636939f141c4cd850083831c740e08724939b142c2448502938f0ed41d049bf92161b5c45e85f8936710a442c871c9363123c33649af92021fe4214890108e21a2c27446478d06191a0b8c16f02e204524d5c97d0519265633e86da93230e7c1ea89049317027c05083609313075c2d1417f82fa25140bf413f86ce1624119413d827e04f4492464d8a9e213c41946478afa19d2067c4ab0c9a191a066c0cf019a246a27cc90108ca13e424a498787de26b43374985827604e4492497f920a062407081188b1316242c3836692fb021c27e497b8d8a1b7435f49799206218c2e785be92e718ac48149718b0616041b34967884208ca4b2c3c5010e13f24b0c0e910e101be126809f00dd0e3607683db07661d143a081d5071a0cd24aec9050316020c0be495b847609ac281431d90760c742f749598d921afa4aac67d0dee105a093c3d507c22172090c121024e137a4a9c3610da603524a8c48308b9252e37b83fc928f0c0c17e890d116a19ca03fc07f1201250e1e2866e823324140c0893b030500d64818035023124a60f680a1125125061ae894b06c924fe0cf81a1123524de34986790bcd24d60d681aa925f07440d5492d8d362412495c91107aa0e7c355c13f027a0d82037c08500de1aaa494c03b021200ca372c6e507020c0445b4927898219b216fc2df0ff6242a492c1ff04020d82491c98d120210ac3f887eb016a01ec48549219042208c1b346478ae2191c255491f9042246637186be922f326464d86d91906237e6358c7291b7242c3f585f89193241c2be867d0ce122de1ed80eb066922a66718cf288a3335c6598450914f324c65148a598de3212451cc6f190122866258c608807100c61a4803983e30d23d1cc1f18751e5e3d187968f8b2e0c5cb479b97062e723c4c58516d91e165ab8b6c8edb2d5c5b94447888e2d223b4cb111651104e2098b228de72c44591444f8882200c626444188061e6c61b44038de6100c220844f17d11bce3b48c2088071bcc20188b7175d1bce30288a9173118162f988a7170917ce2c288a516dd16162c288a316b1161622388a11695111e21f8585166d10fe20984471649104e21f84131625042e483810b0f8914ae48385890d3e131433444b18ef6118c1b88605091e12c223fc37d1046184c379444d919211fa1f1c8df0a55068e46d85f28097068c02541c387c6070a1dfc3bf08990fc61df8aa707e21e2455d443f877e10fc3b68aa88dcf1b9c3c247b58f6a1e12463c7b5118d245667e8d0c922733ec68648ff99fa342a47eccfb1a1523de66e8cee91eb337467648f39956115a478cc8d193d23be6458c9e91db323464e48eb99163272474cc6918f9239e6208c5691cb310c62b48e398863162470c44b18550f0e5d183c291bb2e941e148d996f62e3a468cb79171d233e5bd8b90919b2d445b1400b80162d02226caa7087d0efe22683bf14fd113653d8a94881f357420744459ab6103a20ccd5d1ac110066ad8d6087cf0f9c595400b87ce002c59643e988022c521f3c8cd0832113422283e907ce2b7a466c4011631232e2008b16881f357c20743979aa20e5a3c2cd410f09231e69f8784903334f440c48bb9a762062373cd170dcd1ed668a86e68f1b344c3da45279a22149a22bccb908ad115665b84548d6f32d435b878d19811ade35b8ccc900730cc3cdc7691839112e5f7844a88932fb4224444397d6110a3cbcbe708811da622787970f362f943b48bf48f371e6c60147978f2e30421e1cbb5078510565d9841488132ec420447a3975a100a227c8b7089e1e8c5d5880317751e8e3d18bc8916f2e54454cb81114f2dac452cb5511472d1c450cb330b0b2c84223c413161d10fe55c83f088271e242c28447087e2b6455b84128b0b16145814789954a1db653d8a908777283c1dd4459941a0eea207c459081e1db46b5440f881e35ca22cc4590f121db46b44789881e35c2373c6e71a561e2469046e78dce34d23dac7b51a521e2468f47b58dce34ca293c5271a4e1e2468e45278dce34c222bc4570f1a) (ReplayFast.packedGroup 6 0x1e5c3b44afb921a22cc18e4af9917220d257bc8c510692bd617f8af386020d82578c5ff0ce52bbe180830305fe0bf41b0890d12220dbc459859b10d92bb6459891095d724844364ae985fe28c2573cca708a92b9621c857495c701140194ae18ec624422e0c5cd0b812b7e0eb81af0b892b7636b89b28877232c47a4047808e10ec481406780ce01ac0b04a99992a1ade54c8ca50d6d2b6e4228d008a6f2cbc29b8b30825f2cbc0978b3082ff05fc482408d811a024c0b0408b8116023c0b04a218b9a288256cc30506d92b5e00f801d13f229d44804a6b94d61e324b6c7db1211229e622896d188d1146453845092eb241c2be86990ce112063828480874b24441d0897507491d0621c874095ab203427e49d3901a1fb43f449a1920e0fbc4d086708c6718d44d486328e0317dc24889d283f707ec380890895a703f41b44ad1920a2d9c3228acf96e22e1a534c42914d1258e1c0833b12c6133a2f1c1890bc52b3611f8acb876a0ea207bc33501ee0cf24afc90d0a9a17ba3b9c7730eee0d9a32ac4910cd9192e5be8b7f0c96195448e4801971a20045b38b7083bb242410d895f03b92b2617f892e943b2874329836c869f0d3c48d441b8afe106a563c19d0a7714ec4834ac580ae01640594ac39932341c6538cf708aa2b0654b8ce88c3f01ec30f4ab791662ada55fc46d06d92af61c08334899f0e0419e44cd899e13341b348db80f601f446d4961820e25823f8c7f10fd60992556c907099e2ab255dc53310652ae623286cd06cd0a4e149895f05212ade48582dd00f609921fec90712e20ff2556c14702862ab44834ab18d3618ba4d3c9a7121901fe33f847109d101f603e807e955f292c0018368955b19f44b8866a934f20dc4d3883c9557000c1538368955303a419a4a4590421c0c4ac46878d0e1a0c059803d120114764868367124229120f1c1e3120d0c5648084290a39078e34c88c8834b069418a81e2954f24243ed8c4e954b0b5412189e093631c940e0831f06d9130e26189b093331fe43ff890b046a0b32375c50b0dd524d628089990a0902c60ae80b102c121c621c850081bf035c06f8870846f08dc0e88934887b03fc1b44047808e10f44844aa195460ec254fc46913dd259e2628583086a259a54ec90d0d920eda12fc90b04be25bc1304a57876a098229dc4c90a7529561c7836c93cb24844ac47fd8fea1ff448e49159216265c3cf4831920e12fc46b8830913f227c67c891514d627924f4c4b3082d0b7e44f82df14ae31546338c4f13d123ce44f89e48f6b227c3da48cb85be23ca228ca5705be1142293c89f0a4d1ade16f86b68f2f2954465460594061e5a221ca0308850eee52a83bb0c0a2e72224ca030891238650188e087d329541f443e794aa0f9a220ca5514060eec22044038776295450184028f1329541dd87888be729541dd85f2889f0eec52a8a03089e3182209c3bb14aa104a54dc3bb14aa18145cb444794aa0eec223443f94aa0eec21f43b194aa0eec1d8458594aa0eec2c28b72919b002c46648c7913e231a373c89f0dcd1e3644f878c91ef295c47b48f594ae23d222ac2df08a9115e16f8cad08ad2a6652b8cd8952f295c66d4a95897212f41b34a938ffa0eba548c0eb10e11f263e48906951703b40c04a8985da2e2a543c16d085a1bba4ddc2e305851e863cf89bb0f412a163b7877106cd2a0e1c080e902292a0607c836894ff16b44d385a694fb243c1c481090dd929ee48082d7007602d20f7cb7d032a2dfa0f4c1e903de0d8253cc9110c16231442e4a778c162412279c2d509e529d655a85131565028e53b8a79014612dc4804a19921631b436c8a1894e724141ed80ed02f529c6299855102c919a6483860b120e101434d89ad0cd129be481869f0b8929b64908a5106cd29ae6848cf119e929a634585a494cf33fc5258d0092670eec52a843f05ee111c2af8b1e839320243f440bb88b6072410f40b7920202dc49980ba94cb01d40c5816494c7089c61c8c1b1845158616a8560877f1a6c30483be94c31bec37f836694bf07b452ec2d70b27164c1634a5b85c608d41464a598d0601ec4804a51921a22cc36685ee801729545868a510015295e4878cd30606335252acad50a662b5a44fc89f121d0b7e6588caf05be294e3ff890094a30fa41f344c7898e10cc4b34a4f83a629361bf83348083010401280329497213c426836c9493021c24982908c9b19344864a4785aa0b3a522c6c90bdd065e0ef819706cd290e0e982e3052d29060d881d709fd28fe28181af09f928f646283dd052d276e482848713b5143e2878511123928ee28584870a0d265e4cb863a94730c7c18c879e946f0db421786ee946b142c2438502807f009401f8032892b123424a456f92021a2c214856e90b7216c4864a3390b215442b54a31839e06aa2e1c4930b8515ce2b989028a2b145c28a891c945f07dc516c2e30f9527b625589ed06d928ae19a833d039603441b44a29920617242ac83f893fb12ac4fe49e998ca31e464389e8944f12ac1b686d10e4927ee4fd8724944b0e0c3a048618e9e2182511c22d06d1152e1e883a887cb17242a583e5131e16b211dc23b04d613fa510c5c906d91b0e36186be943f094c0f384fe825b2cbc0968b30943b2df43278b7e9437157c58f86f2943331cc1f8cc8319290efe246862e8763)) (q (ReplayFast.packedGroup 6 0x284c555858e8e8f119424a45f98dae17e22efc3170e8d175e2eb85df06d92d960ba81730dd6141c4c98a3483272df40c98b7e932f1bac4cb842d1337266c28341d784960e9a0d7c1af03ae16fa4e3c911047e271a5a8c38506d92d0e11a8246967f0fdc16149bb849e1dac4dd447788ee28341b64b1b880622823a3c90908f2264c3a345f78bee1252544c6d918d522ee45d86ac9267092c517489f9686112c44f8b3e85bf2c6c5a182de81472a24051893291e72d0c47948a1963622821ddc0a315120eea474cb1b11d11ae658d86b88807028c54484028f13028c54487888be7028c54485f28827028c2094a9b81462a2454d444781462a24223443f814610fa1d8c0a307610bde54482f68b0b2a240518584919b2a24466400b9512002c5a88b64872f2d0c1cb46ad96861ab25decb1b18c92d3e5448b4e969b2a245a64bbb9636319a5dcc7f9137d196634d86eb0a83150428144ad8cb212b42b84bb789661bac27846418c7e1902227c4b31022273451b444195122c6c051844111422d142274bb585da2d9a4b2cb47070a292a2f4c727175a097a175c90501ca24140c485e912ca05f216cc2d905d617ba5d9c5fb12c12ec65c48b530f092d265d68b48975f00c41104bad916601ec4854bab87b606325d4c54915051e6e3cd840895e3244445a8af081ff03fc0698368974f2414076811895731b5c55c4a77879e0f6c53b8910968b30bc4538c309687352c1ee8d4c90032ddc4004a8b8956188c484837f03ee074c171821e824304845458190894f162434f86748933129c4c68498832b021c2834193832a064c1b44a89968604dc5a2460d920a2da45ba8a88826f241c306813712091c265608cf68e0f1c1c3848366974b1f143024451914611425d1c29512760a5a5cecab51566148c290891c9733216c1af477386ce1dcc35f4b978fde1ffc1664b9581462a8c53a843e8307178c0c14aa181462a825a0cb5d16e22d025c8c5dd18792e3e48587f908e219722fec361010a0a322fdc5fb0bfa0d9a5c6c90b058e0b0c3fd824f0c752ae648587eb0c75131e38284c68c2f242c48a8ab90c2d2e162f589069707041c084849e94ab0a9c3eb8a54970310245c38b9a819303241b44b7b851a25bc14749b5936a2172501ca190d6d102650184088c0b280c30244159406105246eca0311b90f0e50183c28883280c22044039406100a227ca03089d274e0e98618936b26d442a44b5896a274a5bcc90b06d2137c0d9826696e712d43f787e896df0f6c4824a5594aa0da2512c37f1449026e0e9888901360cd25b6c55b0c052dae483858711192d8e41b831d060e0db202fc05f00c605e21a0c0ed06812d66077855b157a240a044c29701120a325abc3cf07ba219a274c9010ff210a42744b55902e31fa507cb8b100219145074b4b9222182c46a88c310691e2e2558717084e2772131c2630f1e1e2c4d84b498e4e22d40ae4b4786a20d4c1b443038606243a2e0c903086217022f6cb2f0bda2cc2177c90308721a7c1774b4185da2e1a59fccdf19c92abe1a98aae95b306e456c85aa93ab1a9c4ea4a23988a311c0788a22967b16b44c7c98f0b552cde33c868512392cd621885cd0b7d127624e890a966700141b64b2d94962aea557c351155d2cae526837f01360cfa55fc48f09f9127655f849c965303bc526457b828a052c2bd85470ab62c62378c8230de106360768abc830f06340c3891a964b31143118c4696470e2c2764b218232062404c4a03975206745d343e794060f9c4a68b2687cf0f9c59e494d965e2cc458f894d16392c6e62e824f18b52c66490853e962f08fc4f74b158e4e22cc132451f8a32147c1b64b1389662402588c751045a2422548c13106022a42491c72112461c92587c493147d03d607980f504cd2c2e07f80fb04cd18062fa85ff0c02241448883d1047e1ac2276c3d109d920de4868837137a20ea584c4c1098a0d9a583c4650cd92c163f381fb0589019e045808d00ce027255bc23505c6079455b4b038d3612cc2814b01896619d257fc6b715fb325464b881718fe228a574c5c90a9a16aa55bc2d305992a5e40885c292af1dac4ab4a8b824604ac26f4a8796fa064c5bf49399216099c49c826892af22cc4d548d98d360fba467c8d9119e2df45bf8b7516d2255c5b34a83921a22d42f74a6d8fd61dac3f44a4590e6094c27449ab922219cc4db885491ef132c33548f5849226ea1eac3d51355232e46588f688af115c47b444388ae23d2204c4090885280e1f38b3e91ef2a5c47b444b952e33aa224c4491406112c616468d889230a22eec449184d115665484548bb31b64485858f0bba17643e6419d833a1a3448049e582a6279251cca6d121927fe3938ab693d324442ff88748aff241c34f89e887bf231448283df1515131e2bf84c6932f05a4543499585c607941654991820e2a0a4c3c9ff1209186e171861a92e715f437b897292c3265448349378bfe244430085f51321247e3bc891e8f7b17f423389268eef24dc483423787a21ef20fac1f515d107ae0f582ff046d130e3bb84c28e7b1df4522441b8842106a1a7ccff1a021cf41a747a1860225821dfc7a112150c7e1df890486330c64485831f132e28e247dc987120d23e62fe848308be249a23ac07d11f611d21ffc07d07fd06f626c81bc8377136447c81ba8ed3) (ReplayFast.packedGroup 6 0x19ae48283d101da05e22fdc67d0bf619aa496c137026a24b447d4acf96b62b3c5cd4a1b8ed22ce450d8b3a87731a6c1dc492982120d8246dc6f70dd9167e1c48a7d072a1bb22a5c59f0b3217ba056c2fd03ee02b4480868307121bb437b84b30bce1a6c1d98904873724340b981770a9a2b644194395820e0d820dfc045125102b60fb8c3511ae02b4482860b12e61f1a056cc3503ee2e1c26c8135121a22cc42c88db037e0c0c06d839b06160e5421b898b0a6615440ae82e300de0b3c34080ad02122b8a0dfc1f7071206fc5c186ec837f243442c81f707120d941088135046e2c8c2a580fb020603641d68c33037d30d60fb8be098670dd40e18376981b17fc33e82a8970f1dac1278a2c855319ac4d18670834f069c1548a8496332e1c20a492f925e0d82439c5dd18190b7e61e82de8aaf155c2a18b188a9f05a42a78444897b2404212850d10e50b7e63f82de80ff240425e807e984f2a846134c1d9906309460e4c2d892618d25c7c69b14690b4616882e105910e0e1c1890e938b27145c74c2b98a623a2451cc6b114530a65d2864517410b7e4848c1b0fb6308c62988e905bd309e3b48b388e3b1b5c38e47298dfa1ca43924c21921230bc3ed8bc8983f288c1c28b24893b307c24e4257921230c41138bf283e707cc12b4c1f8d9e245256ac43915a9307661c8bb0881f24844d54397872e103a60cc8d70aed0e7e09b85ff073d305e24684fc982b04d45664c13917a2b42608c43903e12f1e34f85870b122c2455f47a983aa1ea414b4ad188de2f1a399c733143e0efa4ceca0b136218ea204c169081115de264857688ab325422a49838d1a30f217dc2fb06d914fe2c4853e8c73267431c4569876a08e42b44641986224246128bb91872306c1138a5c852b021c14a43a58e4e22cc1d244458bea190431043a18e4e22cc1d04401880211120d7c1af06d917565688b9a8ba72ad428f8ab2883f174c2ea891c80ff24043fc841f00fd0e8e4e38983074515fe33f857e981f0ec43794c0d987a302e6298b4c97fb0f140bc48a984962ff21d1c23f07451b9e6738cf51a121e34373840111521112604cba50f45301e55a80cd15652ff61e7839e952f10e43538a9691531ab42938d0519be22a25f6cc1b17712fa64528afe979f2d4c5ad876d17d92eee6448c9897731e8c52e8bbd0fb630c44014ba196a617cc5d28bb51535124625c8490946333fc5578d008baf2cbc2eb8b308d6b0b8c35a4999885a16fa12bc257146112560a98143092923763f789988af7056c307857a8893237422443c387861122470c8dd11c110661e188e0872f0e5c20c4401872e1002474cbbb11d12d3e5dd8c78969b2eec63b43e787ce2d3a20acba108292cee59d8b4c971b1aec5c64b219642241246cc8d9120d17e62fc890a8f8f1f1c48344238846240248ccbcf12151d863b0891895870a841ed823505c6020c0e9829892af255c48849e5828e27924cbcbe9120d17de23185f693232ee44854499893224024b3c6ff12cd1f164c889028467265c56140ff84662862049c09301fd18163e2860497f72ad45598bfb13f12d0611f82d513c12ac64828493156128fe34d8a3e95372a6c302407980f2027233ac5f50ce901ae0bc806b0301266e5c3879a932f2ff45a0440982da265a1ddc3bb081101fe03f89008ddf1bac4cd86ee93cf23f44f34c0585ee1db23e2c78905da1f121f8c3f108a92ef66288bbc97d312cc34d8be897fb2ff45c34c03810e1aca02dc05b052d0b2e11a82d305952f560e98bd4871f2ad4559838f13f13006170891a91b32c2446c47bd891a1ef245cc8b912212ffe193833297fb19145b44bf797ee18125fdc0050a3d1f1e34d87c697f3112c67b4bf797b61f125fac42f12692a9e5de88a7154d2fce61c8a5c97e31a6c5f7c4cb07dd2fb656182ed170d0b7e4848c2f0fb60b7a0ebc911079e075a2efc23503220a5a203c3210bbd067e482819f080d190e3218908973f2e7c20a4beb99fe2d1c6804be98bea19fc33747dd85561f7202dc08900b62b4a59ccb39169924be0f4892e8bfb0fdc2fe4be792ba2d1a52ecc4f177912160f28a5c871f0e3c28f445d890a11725f2c6f305ed2f8e09c813b06c12f861258a2c929f253c0bd48f398a623ac5dd843b18ee23f464388f297bf0bdc5ae4bdd8d3e2b925edc2f70f092d966478c9114261f7240cc48716c91ab640c86ac94ab309461c47dd8fba29525eccc831763313c5de8c72845b31141168c468bf322cc2fc4a1d8326001450e42df98720b7a561cb5d176123ce56188f297632d9c5688b7117612f5e6418a9897372e6c204443d85ee2d745b841cd852e022421e4049808e01220d5c1cd03552f56044845a93cf279c4794bd3884a1c7a5e8c9030d3228a25e7c6d71166282a5e6ccff12ca340259ac5c90a9a16a2544cb35120508ce63a8c8315fa2a2464a40c796120d9c21a823281830304063465b89822542256c65b0959228624787bc888325441b34403880611044508bcb844e306a5e4c80311412f1e3e083be8b37241c3058974892b166c24a4bc59022124c281409992fe0262361c6dd0d85108e211850d09d52f0e174880b0f952c1e37584ea892318242488b0697830ba451a49198d9a24625dcc471177128de5098369054f323c1538c90946b28d451b4bbf82da28da555cc8f1922)))) (q (q (ReplayFast.packedGroup 6 0x6fc2598041122202b406e824f0ec61dc43b7897103b624141118af312fe0b8c1c481d306020bfc1ed85fd17aa011411041db8d36182c0ed42cf837e12cc3418041122203741d9840512090956416882f0b49088e09b83fc837f09541818901121a010405680dd05ae088c482830105fe06fa111c9570445095648680ad0082240412a83b31209095616b891101ba088c2648668844724441838669049e132c4ca420b8446082a0d5c6b911d5010617e8041120203742598683076631042028904808302b4020830906160952020c0ad00820b8c12582d7059e06ac04f859e84ab0b8c1258c4a83bb1a6c2d540ad921a216436b80ad12021fe4214871b0d0614e42598a4506260bf405680dd120212cc4968255121a216436b87f908521c6c341838911b60e9418283a103ba24142b4831886272444459832110422a2c4b8830484ab240425987f90d0610a429c890d10b21b5c18984eb12e20c140ee86a9134e0c0c44c83a104aa24121d0c4b30d06037434d840a860f244433485a7098a083a117c911106a23ec1e283de83e7178c117818682330c1c31c8636815b243442c85630fd61b5c1f680dd07120b8c08c8303015a0bf408c40ad9222255c4598b87134e19cc42a81370bd60f74056873d00861ca208cc90d0712236c08c81f30ac504664888b87122203741d989050c1604620f9c24b05c6243442c87eb0dae0fb41c488890136074c1e781f3039a010c3a842d98a8e12020f9c04103e60e2446d875f0fd6243442c86d701ba132440587e90dda167c381892d17060dc41d0836705b2043c3e384a31209158e48686d70c8228b412483010ac519065168249049a167a1d7c685075d16ae30488fa8b2f262c162435f817217b41b6422d8cfa15442d5420d88de1112105c1c7043d03c652e8641045a03c40c98ba481bb19942cb891104161e1c06e8301049a0fdc1ca838903ee0d7c171804503a6088418189010d0612cc10683208f0f082c0fb838914fa1bb408383f68f032a8450d46658416199406e85971222235c0fb8301121a1b5c2b14665841607dc1c48a7d0dda041c1fb4623956a148455946178b9a16a2105c787060607dc3c0890109661a0c2cb891111ae01041c481f5121a22cc2118321156e0b8c0e982c3059a1ffc3fb8c4f0c461bdc2c185810cca0d7c30b83dd04161eac521822100861f723fbc3c50d362dbc48280ed0602017c01c8c508643243436b83208f0f1e044808597122226e434181f709660e2446d84170d360ecc48247818b2e244446b81f714591c7636b88b30e3a26c4210892112bd16b659b85ac8b2f165c46b8c408de31fe456e46cb90b60d922cbc1f71882092c51786b509960bf44808683137207dc1c488db082e1a6c1d9890489d71e1c3c08596840b0ba41664203920212cc34182f503bb24043418b06808307dc02040db921a036642c8551086d02b648281d301da2f9c19b404185c6077448280d9060602b448884d90712243445989a701b60364056820303ba010206dc9010d0612cc211832107b6074c076833717b20d4c4b280171899010606d890500de0e5418184d91222243445989a707120f6c0e9830101da1fdc4c5833717b20dbc020835306d2043c4ae8a85026e19ca101c0ad1222235c17181dd120a036406d830309b20e241ed81d3060203b44868563066e2f644598901134e1a0c259884f06a62134211832106da0e1462641dd8d3602b4488860b01b20c0c48688b3040602b448880d9121a22cc18081d305c61a6c30580db060613641c488d70c4621b42b189010d0612cc2118321156e24540ee8221008601143ee83f71479080e311867283bb0814101835f03ba0b32190c901064210a4275456385c6262c51684850b2609341fb82db072a0114019856307ea10ac30346238ee21dbc5c38971189e2402033c5e300ce0da206cc3b301b1174628289a309fd06fe03781bf06c1016e068805a8b4f130433440d98712236c06c440f8ff210a4303420f922222cc20741dd849a0e5206cc0ad120a2444305869b10ee02b406c89051222182c34d81db12022fc451688f5049a167a08cc1d3122222cc08c89ab104223620edc68316010466378882316ae2d62087c90d10b2151c411843681b302b448884d90712235c46d8a7d0dda0d94171810710b60fdc51685d1059a2404265820f0ffe1a0c2f383c508520bd42d3871b0c0e29140ed862306da077410f80050d36010c08780d9120a178c36981188ccb244433286cb10d92bde488860b15ed12d638384b498af03b42674c51872a0d8402284fa824b04941b44bd981f62f62579c3c5189d1fde06d8af2875f1fdc1d74af98992202c57c4bd981e60cda182c30512192be62408a6c916324442ff8af88b5f1adc5ec8c94860b153441983050b5d0c8621487f9121a22cc42c89a712be1c6c19086ea875f234c45883ae87db1c141f64c4f8d0612cc2f34c4d86d2116c02182209897262c16b82ce989324042388314988f13242fa869b12a931162fa869b082d0e56084839481370f3c04d4c439a1e1e323adc75b12391d4610a82210dfa1d443924adb95b633fa036c13b00d9310617e81d6815b0bf40564c3b8a9a1baa056c0ad03ad30de09b8416986b27c452085a880cf01d4033472983aa1ca410a4c33879e293a591c19d0d0602d256cc4270e35) (q (ReplayFast.packedGroup 6 0x1ad60fb86b493a707544e94a078f3e245403e80b4817702ec1b4494f94c2281a0bcc94f02f11ca6394890c941f1adc4e4c6d91929057603d815d16920ed442a4079810601e24c6c0ef01da18ba4a4c9710b4924be34c86da9257243c1c082fd06c517f61ed85fc91f3010448748f5921e0c0437648a9970618aa450c19d0bcd1996406866489f31dc427c47f192220bf40eb478788c61262336c98d0e49002617280088907117c241866c8ca7074c45b450b941e1fc2278caa10f0d11b60ba81730ba510ce1768653120909b6259846d0ff2142c214868309e1094613682510ba104fe1b38433027d0dd61f38b0d07d10be642d83748383070417c45ab85ae16aa38ec71d1219127648587f9093921f6628890290d30fdc497485f85fa286a223c8f5120108ce223823281e303c4484459f8b3e243a2a7c1770a9d202637e81fb0585139e1a384e687db0fb4484412d827604b23a0c1f7121d046617981188417082c48446e5981a241a0eec1dd120d088e25982228d7b313c483457f8afe241a1d1c3a3122119d6568890a8c6722a448845df9826242a2bbc38310d112464888867139219ca206c63312090ebe35e891086ab217c1d742a98552241a18ac76509210b063b288a0857b0b6c43e42ad855a323a15bcc010bbd0ac63a08908852f006c00b8124851f008400e812484fb0f6c1474241881a08da073c0e7121d08be1e2869b02f1064648581b3053a24e20a8c8f91495049e21580b481cf241c10081ff057a0b04093820103fe1b4c0734127922224ac09e8681010a21bc03e806f0629039e486824102a225240fb890903f60af41588a530eea0df448189090dca133446b88090fd21fbc480890b01ce01ec09389671709049e47d8191078a272c58a812704fa19a40bc41918eea240c08380e711f60f141ed83010702305402780f70bc608ba0a8c24106fa252448181f712121b9426688d714f2021c49d815112ce24220a8c5eb0cea235c0fb8909101a07ec120837d0a622dcc48084cd0bd60d9c336807d0aee0b0415e82b71292240c529890b020e039c1588297009e0d541bd8387142a03540cc819b02a2064214bc37d099a242c07388d706ce14c42f5866d00fa07744bf8b2109be03d414b4a799292240c0fb890904821b941ed824106fa13344a4890303ee039c46b8a7906ce17ac0ee8bfd11f529e64b3890894a7235c3b587eb0aed1b96372873c848307dc16081fb124a021446b8909101a132453682411215271e26f8ba29293243c10081ff057a0b0448389c7121e07dc484890712921dac0fd88d70fd615da4e3c911125604f4340808510de01f4037831492930f6c4a4890711ae243c0fb8909056e242c2be841b111a10e4406869f0bd625f4354873d12192526264890680a3087c02882148c4b243c33983030c49155601586d28a870e54315453f94420fe2232c46507f90446088829b127d032608e804f01910876484821d1262087a07cc91117c6271a033c90b00f6098413280b101f2019a19fc5550a8614fa19dc33f12920cea521c925162d114e3a7845294370f4460a42ad9922284c15647198866131438c4a0f83ee242228fc51f0ba126c62a28a68931f2c2c07a833a80e3242c16a807104c126364c68720930f241409a819e92d7075419b495f89b2099a027c11d009e0452496c2a104c920b6416891091eb262c53d8360919315f45744899921a154445a831c8307060c48245fb920e235c2ff8aad0bf520be48888d70eea20b657b89cb14f11ffe49089108fef17fc45a886c8c7322cc31c42dd91ae2ada01ec90b05ba00f45bc47f192120b8c1fa456792be159c41e47c78e4e0ed4433479b961224d21aec6f706b91e1e58e8903161a157c5f2476189f604740278a2a8ebf074c595475b920e17fc464423384662e6a3acc90b0fd6243445988591572246438e4751992e1ada114c4d90bde216448641878452061a394c551150506460c887f08d5307543718b7a8ceb0f1447d46658dfa29b2324cb5b0c1a2ddc5074585808e10e41fa4557828a155a17bc2e303a60222119caa10f2e2c9c59c8b5d0b0a08cc17b464786020bfc4c5464183a20bfc5d546399222235c3b5867287cb15f41f24637920a1a6c4c345ad80de2a4449245ab8ff60b544ce45a7921e0e0417e881a8ad329843b042f98bde20f417c871685bf30bc34682de8ac72da454d453992021fe429c44eb898223ea273c649019d128e60d8c2088f3242410b896b0439116e30e857d08b62cdc4c7445b8afa18742d6440d85fa243a16dc2db14a5091617e8abc825b0034122807310dd04965978b310abe240c09681248817262c16a823505890fb63a6886308f10eee129825b000d0bde5508797164e2ce437982f7179e2d4c2f983bb176a1e6a1f0c4cb0bcd0f7e2138a7e874b2a1c5fd404183ee0102056c4c901590e864b88c0c864324043fc842909cd0c4e1718043008a0fdc0e641bf922222cc0df430b89022dca184c90501da1032183c46509d10c164b38366859f1d643ad42238d3e191a0dfc9210ce5037625f894a815b1a6c33a404185c60104488890d11660b3c18180dd044621544d5890507c219cc30a8137037e02b41c481d306020bfc076833712ba0c1457989710d9a269c1a8835318990c164ae890512fe05e422d8085044201141b04223859e) (ReplayFast.packedGroup 6 0x30364828b6905da30065b88b1897fb0f741e887f68ad315a41b343b187622ce459d894d181d2fce3488b26932326444854bb3961a157c61349c5961a2a824c8c6d7117a27144c84895919a225244ec76d16ba233c2b1889c97471db45ae88cf0c1a22725a6cc5516992d3e62a8b4e91d3315447448e398a62d3a346c68d11c52e6e3468c3e8bbb17744714b898bba30fa20acb8908292d7e5c48b9a86eb0dd45af4b6186ea2d82005c37500150f9e1f38b5e96bb0f9c5b0476d87ce002a051c0a30ed91e1605187849543028c5ae476995421da23cbcaa10f2d0ec61d887688ec3216c1c183648d8b1b141b34085810a1d8205dc0bb12110326064890295f3235c57c4b6f974620da444c8891215253e0ad894e96272ecc483413f961204fa2abc60f0aad0ff61fe89068b831704481457581d215d224cc381093118e631c891094a7294c48641bf82a606fa3fbc7f7122126d64da891086af1dc41ab4927878a021c283433f90460cfa304c48d0c12249a450c4cb1141046608c8904835f07c40d741c98dfa0722513c47f06cd282e33e8a0a8e031dec3804895919e225244ecb9f078522565b783c28d230ec43cb45f3920a2da41768b128ac724145b3864516250ff62c387c886930ff448487710ede241c1a444b78be6158a1fec89d112a1dac3b8876f144e240434884b707f9289e12d890e8d231ad44874523956a148c559412d802604b21a3c691068d158e6148562894307b4250425b849628ba0b1c0d302c5079e0f3825b0c6926f625589bd144d2bf64528afc97cf22cc4864be5878a23ea0c8c90b046a064251fcb09147d2f764888763118a0eba5ecc4c911ae19925eac2e309e5286663f8a18934b19c44d2841697a70bb45d249c998da242c45289c8979f0c0c1ad4bc192222e5e48384b30cd1291648084291489145e67f8d01109a0d44156430d99fe34044258adb0ba213f418683c7123a145c5334aa784ae2a9c52e407983160a8403c469d92022e5c34e4bbf93a226721fdc013001a11a41fd4bb78cfe11c45db4bbd876a2ed617e83a8900729745de8b4510052ea65d286a7852e17b450e43f3920a1a9c2ad83f28e8f24443bd882c8c23241c01c83598082240a1abc6110e8d0d264b3810f06cd0d1e1ac835706920d1c2e58b37000d26b642c89ec8b5326b42d44ba3921a151c4d386c906cd2e2e0ea8baa970b0bf461949a995ea293a357c07b0d5d170654489a90b812de60a3814310b210844a4464f89960fba0c7c64f031e24123e9cc8f0fa63242565c239159522c6488876311612dde618890911c6239c5e585dc845708ac0c343eb92120b8c1f54b75918a30b2593c903163a157c5934b6f8c922e7a5accbdd12051a262f5822289e313c43c2467b8cf61a2448e46a5920214e461d869c8aeb03bc352857496af2ea448648e5883a29fa2cbc2d50b2d238e47188e5168a30f2379c2e9101a092c5a8411f921e0e2408f454f95421bca284c49310221422273c0ed0a21033e33f8471117a153a014c74d0e96139c01480ce944f12ac5e98a2691e717744738c3d0d7223ca5a8c9250f952c9e5938b3896932c2460b836683d307a4503c2d70b2d0cfe0a2814b02b6184c19f456d870624b2134c90b0c761fec50341cb92160da426f81cb04d203ec2b64b2b809e28ac08e461f80fa187a19dc3830702240c2be85be8673315c19d833901de1262590c6fd183112661c1837f093224223b9c4cb0afa228236fc9070d3e1b6a362c6df0d8a1dca589cb751715212602881cc8bc3210c424891c83fb242461787db17e500ae484830115ea07f401583f48bb72cbc59885db0bc2247241cc839121917a645985e883b725c40ed42ad8bda0ab24e3c235138d082e171820a8dd7059c3754b0795ea00ac27d4a938d12234c5494b018546207a375c169177d11ae375846a95cb07dc46e48678c16219a565c3cf15951ac63588910907314cc55d89cb1071044e089812088d719fc23545118a22240a558c90f06fe2ac232bc90f03ee195a558c1f70dd92016482869b09260bc2288c38b0229140e28888050a0529a648888d70eea251a24ccae5120511ae23584988f8b25c4054c8590aa229a204bc04708721f12047c0a9012e023a4d8c9050c162ac246ec2e311b91b3e2c089b08a7310a42d2452f85c62f04484420392021a0c21485390ff2103c29786cf12e2080a519c85910650bbe33e8a32835f0bbc0d74ad5810e1a7c2648ad4925b1bdc37640dd81ba241a03bc90b00ee24b256ec0ef12c5282e2a889488bf71df43bf890712e217ea1d0c3a1120d26b64d685a28ec3240c07683810c82020c1ca8760935f07ec3838592933f0ba440682c8926320441dc4889941618ec3ea836c8f830dfc17e88888d630f3c358407f80fe243a3dcc2d508b101fe03f89068c870b8c3214321920226bc3458471133e0c8203fc7b90ee21dac127892100fe28bc4b389088f73154442c8436891710a4519417b89161f043dc411f921e07f4376408f92060474498811e80d301a4047817a855b02e45a8812480ab015400182ac95a3072c14e82908193032455cc0e306d12a6e40686fd16e529ee53d8910837f24443b781be94fb24443b181be94f7248445a849094f307ec31545a790b6169a529c8590e5126f64de87229437132c2c982d516250dee1bd83871235))) (q (q (ReplayFast.packedGroup 6 0x17fc1ed84fb0702068401a885908b20c0c41088231242315c40d8b090906292c41984d904be044c1334459921601ec16f8a53024213641e0825e888b154445a85ff07b6216436b87291066043c181882112422c2462b84831495049648888d701ce049216fc90b00f6257c52941558fb6302a092c911116a17fc31240d1873e240448280d10716243c0fb80410dda242c60986470d7503461cf89111212264c21c8435085e19f458689050d3617fc4808047182603440f088211122208c584866e81a32a3c3cb876d16ce241432288d10ed22d742b18901122224244878381191a306c4708c2f0fb6239c42c8ca11a1e2c7c2a888b50bfe34dc6788c9312160b5411a807b1546337c09283031042208c49086ed16120dc4241892514ce03a44c7811b12c6034452589f910662a843688b7106da0ab458c86370f12325a092ccdf15462444480890b00f622d46788a8f0f2e1db432288d11836238461789090fb6239c42c854f0ed2154433e869b1a6e1fdc4628a5311321364222825f04ce0554150829d024a0e3c5ef878916e2266c58c82df14ce2f3464a86e883c301fc485807b05aa21642a8867d116a294c44c84d90d92111412f81e102aa25c44a483e108b1325e4cd82de992b132c50a4c938f7a1b5c4908a52991b0d6c3238a5e9827244433e88d71825314e4908bdc94f724442ff874714f51e8e1c9884318a50e7e1cf8135121e0e7c09b8901120a1a6c3d18c8d03ee18ac5a0c04112aa2d044854c8d920a24241cf84350f461a6c48781371926255426584c1120232542a882fd191a075a64ac90b130a2c5a649c90f073e26143154c8d90b2248421b4c8b961a1da2599cb3302491e8e482839f188e18ac487813902762492228cc1b17da1e8c5a740ff81fe1ada0dac90b18da1b6422841a9836a06a438d4c85974a0e3c3c241cb99fe340456d8a671096145203bc077039532061478bfa97a7153c5ed8bd2836306c40d48a7e91e7235c372482b83f620aa33bcc1b11e518f633b868f0c7a001a1cfc90f07020bf4642867d10b215442d18b79073e154433e8b7910b2243c6428c8b0dae22f417e86330692320449085ee873f24141e8824b0c660e7c1a4855110b21b5c45e88330bde043c11b88211242292c58489509917243c17e8aca990b242c48782fd15952d062658b408ecb119c3b283be99031ef44854c7d921e31f43a181370bea17fc5c184a512092ebe58680b9175d31f64aa874298f709ac31046bb85c607dc35d4c798dee1ab263bc80318e511ae0ba846a98e317fc488447996d211e44824c6f961a2a82479c60d17462e7c4794c69817210f2633cb7107bd1ff667f8d0115b6212c3fe4c0594ba2d3a3fac7f50e961c7a494c4bf11ae24a232fc9830cbd300605c852497ef308c17a447997be11e25a6c8d701b92b3e5ef8c0494c72d6c60045a3836206a42d142b783aa0ada02fc905070203b41ed81eb00bd0bd65cd896884330bd410c4743921e0bf43a146ad8aa22cea293c6ad1a1e149a52cc7ef0a622c824e4c6fb123d24a63ba81c8904b1a7c438405f92062414412811500be24a2396c72d069222aa407c9030b9a203a491c90516d20bb45fb405580aa3392444c8890c39197e6058a63169915c61768ace88f32dc41efc2ed17010f365a98c328793272435b4345879a0f2448d402f920e1bdc017891111ae042429d8902865f2a9c5f642af90b22ba451083df06d900be483802f005a009c008800f06de0034633890d122217ac3be882114b2242c45983af033a1b34134832f0cbe1a0c48086790d0a235c30f88590e0629b439e8b23088e248c157834503aa15c4167847894b31a0c4808a5905aa2c8a633c9070212240c48888d70dee2232632c81718fe320a52bc07b14ad0afe15f8ca098c72b5c09247878cfe1e1a630c56316a619225c4cc2317110e8e4888be30745317e510836d084e16a2519ca331219317646b8c1297a315f45e843e58cfa0f92355c9730d79035600786ab01a911ae23589008433291410c41c98fde072262dcc250f452ed60c88368911f221c44782a895fb241c2ff896093932bf44e443ab87920eac5da4b0f8d362c3a62cc30306b60e04487434187020d0248fc6c9123d31564c58a5e98a721041b641af887206bc4384c27984e241a628ccff1096340207fcc7f01fd313e0fb837f06c9288e4888579105925b6511896c989b30ac10d88e8989712cc4a54c41813e2a7a61fc55f175f303c5ed4b6d855a2f6a4b4cc0b169a086e5a28c38842f086c4b4821680af015c5d74b3b90b214e22c3c58716d92ce648789250c550a5628389cf052925365b88b5b0ed31da459c8b3b129a153a0acc15502b202d207acb0b01ea0cda61ec0b5017e12cc289854083c717d40f147b980f61ee261dcba5024a2f6a619cc0517022d7c588c2ed1831015635b8055192907960f28b110e4929365518a750825271e58683b0838f0b8c00d81c7138d082e586878483cb24240f2820a839f0bfc0e78a4c940321645004c2d90a60e4a614c90b117a1e7a505c94110b6282c4834c278d061b6a5dec239079e2f8c5de4c2190b23082118c37112e1061e0c382310bc507ce5cf8b76830f061c0f9481d903a2882306cb5d0c191a2e1e881351779122e345848a984310845054c1996ce2f6a60bca6112b1304e48384c90809) (ReplayFast.packedGroup 6 0x8040ff83a28203242c16080cf0966132c3338661098a034408082d703da01dc16088bd09961314162810d03da22a2086cc531221040608089210ad2043a080c90b0dae01dc4848811120a124c2e882c1117a1a6c1c085f512220bf40eb81fb0df6270c5308a790d9625044548a0b0a9208b440482c513e206c408c83110202045c24d836d0dc21be42b28a4b10820d0c2da815110d6068c2f88105021a04a41a284ce83af244448586d7117a241434d8077121220442fa81d70aa2216408c40cf921622f434d8077092620444988b0f0a82034426d84dd09c6033c5db849b0cb9097e482869b00ee124c1c081850bea07b412f84cb098213141238b170419097e4aa893101a231f4488863718b22e6444c8658841b090c48888c503fb24843fb41d78dae22f442c85510cfa242425481b103ad046608c883283af21642a8867d121201dc0eb85a3073e10a44f641d78d36242428d81b9029e199c28441b182ea08320c2c90500ee20bc17e88d703ad060e61181fd18e5055e264869b11f505461958576829f109c4c440818102060a0a4c42f0a1a1422088c85b06c501de48784050362111448580770c8e05441818605046a03b41ed838102ae09cc13b83371216243403d8551116a0b5407683db106e294c1a684d904be0f040a78149022206120abc90b05aa0b7a0a8c235148e039c279407783621014487864100ee01bc1ca40778c0a06c44878381088a242c11a840505aa243403d8069076624244b386ed0402206c42d8551116a0f6c62b864100de1b4c4a9892501be055c1be807704be147400184d914a620cc448815080d31b942be86f7121a154445a890b01da0f6c2ff887312be13045f28b2b00d201e2222c605088a0c0c486855104cd11160d8890f0c820e043028405088a07b446d88f306b6041c62a44458c0a243403f85510362243c02089090cfa19041c08b7904ce24841b8839510361bb40fd8861088900260d080088cef0f041de891a8ac716243e441b18c0a10144878905070219f433b890b18ba06c40f58c55020e32320d8c7871a6e181433b890b080a243403d8551116a241433e8c5d121e0b5411a86d918da31fc42c887311aa234c517890912ce158c26584c1143613cc490851d03622a0c1be827709b22494437814904bd158e5c989050c8a2d9c55186910eda234460d8419185e24243ed88e70d7223ac33e8c5d1942337c21d8551116a343c34d85e712be12344e3854116ba158c5cf8765190e32645738ac119e2279c0e5cadb18a20f1c0e54317862e20fa439c551116a19a437284c112bd1e1e30289050cee242c20282d5046a24343c388930aa2216454184d914ad1e1e33484c1098a0e8449086c914a51d9660d8909185e1f6c43946778c0a24143b2890f008224244b3890d0aa2216449084368c0b2444125890f12220bf41e783a68bf72db45d245f7984607f22b7ccff1a02285c1a98bfa88d7011c21c84fa88c718143944405880a0c84485440591e217ec6508b930db2343c645840512da240433f85ff08c6243445a85510c42337c46988d509661e5c4878c7f08d60c843c3856f10b231e4636850d03962b945b18909185e224c4488c5919e21f6c69b85f70ced25b647889010d9d257e48688590b02160c28e4405920219fc47885ff0966257c231890f080a241401c88fb078a03b41ed846b0f0e143448688b50aa221640bc8621010a0c0c5b1495f91e224043674947872a1d9a367c90d0aa222d433f885916f21b3c28e4917991631bc63348f18fe2243a2fdc901121e12fc47888d70bfe17ec26b8aad128e265c48283b314b22422478c90f12220bf41e78c49121608e41d3465d8daa19722f6c0b90bda2cca235c901096605cc23547dd98fe245c10d8c868faf31fc47788eb190e1b646358bf68437238c10d8b4e8a5f1cc43e9852e8bb32b6c628891c871f1f5c1c784b68a5f107c2ec450f991e324422c84f50fb9065667f8d0115b6285c5188a67109a212c28782a1085e14bc0ca86b282ab30bc484898302a90a4e04182a10525227e34d8b488a3f021c28f456185c6158244ecb71154232045ef47898496093c4d547658ee21ef2394cc2518722a9a35bc7db1635063e5bf818f16f91756010801f12d913d60b381691649120e0ba81771649116600b801912d9078613c810a8363242c16a82de821713cc04f8b5081a324041cf89110216034448781130bfe1bdc33e82a9112206c4482869b03c1042e0688901121e044c085426790b210da092c90b09361d92085c39f0216034448885ff120a23143fb882110461a6c58489548217240448780d1022624041cf890f01a2042c083810907ee28bc48489110dee19f421a8c2f18fe32845478797161a1da45ae85511726343c2ff8d37120a22742b1869b173e25541f084c109ea297c4908ab51546306c55088590fb617745c885d51856308c61c8a5d169e321c478891715ce115c44f86b7143210da089c64100de0e52085c90f122222d42ff88d7021619cc43a882309990346068839f12222404487811305c601040fb890b046a291c51784cb0bf60492089c901073e243c02380d11222242421784350872044c03f890b05aa093c33e85ff09f60e040d0803508b2208444888231612250a089c901121e24440898911088a243a089c90b00f608d416a8551116a)) (q (ReplayFast.packedGroup 6 0xfce1f989048c1f0ab449141ef96a62c343b48b5b014610fc0f744958ef612522fbc5f7170107be5c081ef16a630cc5c084330bd90c2e4058775061503c66188b5f0bca03c225dcc8308b22ec222fc3e704cd101610d845f11be1012183c90109760c1a1d1cc7f18e61f741d143f38c1e0fca31bca8d149a24022fbc6d90bee242a318cb5314260a9c61d85f7831e2a1c55544cf899e17da20acb1916221052302c8b318a518063e6852f10c616fa2ecc1cb0bb2201c41245438a8631ca2fbcc7f0fba0bec1e945f58a6628e21d1cc83074512d63b584b48be32484396449d893612722efcce50686168c12f840114d6094a207c6d710b2103a2dac90f0b6a1fc22e0ccdf07a513d6673834309e916d6481803912010e6e54c8cdf00ab33941a185a300aa0e6a2d2cc2f0d6e24222d1ccf1122515de17e8aca89eb33c427a45258a4a1e121aec35d0b8115a636c84ac8ac71e5c593439792221df443a438d99ea0e5c684838c8aaf31ac3b2445f98fe1b6422f44b9930612e22a4c1f907ed150e394807088bf23ac22f43a388aa110c1d1451d94223422071c0e306a6154a284c2e9101a13ca27ac9130dcd13b613c826489cf00141af43c7878e0db226ecb0d0ed1136e5ed8c630415134656d8c510396247434a8540899f1f6c47144b98fb630aa02accf11a0e342467f8d01142e33d41a9805488bf10ec22f43d98db223b45dd844307b112b64768bbb07a5129664184f51761127e58683b0873f244c1cf439b84be0e6a244c4b90e01117e4f983d886533394194406980d22432225c6f70551111661789090fb6239a0c1cc1b0305101617d8c8308760b7c1ecc8fd15ce097c38483971a0e0e321e9c43b15ce0e8e47e8709073f097c683839b88020e363c68252868b1e543cc89fa8687112c67c432b958223fa194cac119f10c466448c9a85f7321c47742df990e326a162c76d11a10b0646688d084cf1db4467400b8016233a12fcd37118d094e69b88ba848734e446342419a7222ea116c2db0fc20b22115c8d7122106be0d7890283c325bc0f041b182ce06c2106c563120d07f60a98c1683c7150c48741d780263102042c93b010900261ec8008822f045c48640d581aa241a0e3c92f120d06fe27389028287050c61041878456061a010c021038d06e6627890e8347054c4a7418582b6155a0bccc5d120d05665e8890282a32694483414f82f224120a4c1e3120d028e08680a2827b1bdc5e74125828e06fa08cc65f02a904363b48aa082031a6c259814880d301a448740d18d7223b2038cc1b0bed01a6034807101a22444181810081a30bf4034407192160b54034830300ee0e0417e83010c8e18044888a69116a124403881f7153e0b1c08482e915c62e64215867d0232154452985a501a21b240928970815b259c513407180ee2424408806905fa2444181890b0c0222d424888d311aa29a4323830105fe02b407683810cfa15445298859106e1364364810d10b2154433e890b05aa0804492846906e201c4367894908560562086c597153e090c084803f17fa0ebc45f811901a2043438585a5024a2522086c909021a1b2442c85510cfa1d3c38a84ad0e2618844a4863108be27b2092c6670cc62afa08cc4b10d9d04364848811021a27040ea87b306520cdc2e883c712c9035646a86a30cdd033e48488110ac901a6056806900ee0b0433e855116f204f41c084ed03aa01dc020890910221b5c16088bd0cfa15445bc8859023217bc4c8892101a215940678b8311521d0c06a40cf819e0494252413d922224840804125827a15b2089cb3d03720bea034c381015a044c48581190c0207ec0fb891100ee242448f8811070204944b884b1091e130406884fd0cc601a2092c0771212204445a85510cfa1ab40688125091217441298c7a824b19f442c85510b4a06e403b8909102222d428d839b0e260e32089c1130dd9046611f868a822f1b544268832821b242440887448203154413340cf90b219f42a881b916f201dc09a80ce81ab22f41c0824110b21b5c0fd813d040207fc25484d1019e08fc24f85df01aa292c55d40cf8aa222f41c0824110b21b5c25282671242193442f8124815b0434020807712122414080810d022e204434d8493117a17d4056867d0aa2033c25980d109fe1b5c42c814f03620544482869b117a17d408c807682a3146c0fd89730ce1045e48888c51161043648280771216045c086882f188e195a08bc9090202241403b8117015a242a08bca7b086a131449840ad85fa01dc482869b070204042fa867d015a07ec10081ff02a2130408b89710ce1054633e869b0bea19ba08bc909123e0e8a056c67d0bea236c05688f7162d04060c2890502020434020890a821b1a6c0fb83810bea01dc086869b0bea0bf45a08ab0821b244446288b5021a2554376864706062a94436410d9222132c26084c5154a07f2080c185120a01dc4848101120a1a6c48481850bea01dc08686fb0dfe045c0fd82d50996130458b820d1609045e4aa893114f2034448884b10f890436484825f120a1a6c03b8493102217d408684b31606273426e84e3137a18dc31f891107a60bf411f83a6821b2424482869b00ee124c40885f501a224c43338661098a04344628637123e276c5a4851b0a92290459e410d80ee241448480d11262132c0c28911162e) (ReplayFast.packedGroup 6 0x47c6508cdf151a1e5c5a9845f18362e4c20c83e70be62e7c2ee82ed16d213745ad8b711702308c5cd8c4d1546240453a820b174a1144488890d06062e6448384b305fe21f41e281a9102227343758a671a1e2ee46398cf10ad10b6648886e510b908c6487823d09b226ca0dfc6d908a90016002890e80ab31b436c832e800b243448083071222241c00280550dce1492064ccdf0e1100160028907060e0154480891111ae2e5a002c90d1202241c02a84bf0fde0c1c488868310b203244838055121a0b6448589010dce24141838911000a01aa064c9090dfa08642c0858314b101ae11a805a800b21644808683120624140768381097e235c3f7877510162dcc38285eb169a2f941ed81bf009e060403580450192001407b86a504622bd202ac0551219109648084b30cbe314456d8a670d1612f440388130cf5069e48586d711661fe42f7883d13a22a2c38d866d084a0db419186cf0e76069c27285e6879b343c65085c0852b28c453382a10a1a0a521c6c8af10ae2a4a0caccff1a02285c0ca884d102628d21a1cce50686168c12f8cf107190e8e07f85de865f2294197431592220c54302439b922222cc5ee405580aa2404183803912210d6648587631166127202ac05518fe1e5c4818b1f09ba2d741338c1b17261064483807716a619245cf85dd06b224240208c6d0d72242c36c88eb046a30c45c882e303ee2d6c480868319420c1c488863709660ab44f9839b0c162e5c06a8d0f11a6337c34e81cb19e20f4a1cdc3591206241c02a89090082242c11a805b12090d66480840f12161b6402a8c7f18da306c5c98a8d0f2e240c58f84dd16ba241c03b8b530c922e7c551863702ea2fdc4f98c23161a0c1c6878a7504ce10642ee86b911d6328466f8cf10a39016e1718903071207dc1d9864103a603b41ed83010bfa0cdc0848045006a016c23d410183f6286a02aca8d0f2e2c7c26e8b5d04ce306c5c9841910b22404483868308520c1c4888aa30c6e29d425989c510022e7c2ee8055121230bc3ed840f139220445c8890b18da30ac60586d91a1e0d6434d84930202197c2f38a6712e212c424a84d50c0e1b441af83cd19e2337c611807107450d6602a8b1f19422da44828901060e244448389091a1e1f6c546879709ba2d741338c1b1726106453a8aa30c6e27144008b9f0bba30bc5c88c2b081e242c6368c0b0db21bbc1768b5302ea0e1c0388ba518e6128c452832f88060d64573845707350156546879712062c7c26e8b5d04ce306c5c98419120229d45518637138a20045cf85dd120e010463686b9121608d436c82e3071207dc259868319420c1c4888b0d0c6605d46118bf700aa182c4628b970d36124c06a8d0f11a6179c2818cdf0d3a16042c1892d039615e4181886d115a14dc5d08bed18e633c42564055951a1e5c4818b1f09ba2d741338c1b172610644808a75154618dc4e28801173e1774483804118da1ae448583070c6605d45fb835918462d4c5868ca1120a2da419782ed070e31cc5d2840315ce115c02a8901060e244448384b31392259c2f58d0f0d060354481804118da2e4c3198c1b14ea2c345518b1f0c6e05d4611832f18e62414546879709ba2d744e28801173e2fdc13384190bba1ae448586d919422b0c07683db089d015661880b9114a15746508d0f19be0152227c90109661a0c678866f19be12b46808a17146221342278a450d261ff2319c911116a154405484b112bd122624486328ddf12c431946e790b21b243ab46e5939620d211ec23d03e90ab65fb8c0b079a175424182ac8d9f242c459875c8a3b2b9c22b8c7f07a61c2428b89131742097c5f6851d080106a648587f90ec622cc36b863b13a206a424d46b783a601421cfcae708ae2fe41cf451d84a61e34501851c8d5b244445987630f5618ea351c2e3167d19be0e9838b066d18ce4e487c4894f17fc33f84b30962129a2b5c909120231cc2078c6c87e331fc36c83f08abb229450744038db22eea1acc6d911d906a60b681a90ddd0c6642c86070aba1b244a442d992021a0c378840f05b20d644844307921e0c6417e863285b321644808429060e0b642b54319921a21644808429120e1a0c201890b0692103c36b87f911662464484871b0632243c02089030afa0aba201c90f05fa2b2a05ccb0d1836100c5e4828f0172307a00fc017003d183e5a98b0d16ce1e144828ba91741149646b84c70d11007e482801f12ba251404c44f9974a136c0028524870f2a34551820a865f24141768b6916a62a344808aa3172a1e14604832e80130e1c0044423920212cc3418422896b24043f684f909690cbe5a98a5d065e1754241860e89f3240448384b30c2a13e4337469597421ca2267cc250e52133a26dcb53120a2da417684da82eb2a340ba45ed96ea2412184c085061105d60f78ad716a62c343b48b5b18661a540ba85ec8a4b2c345468901175e149234acb53151a2c343b48b5b120207bc6008c3289b7136c5d2465f8966197a345c50d17e9197e34d88188cbb259c25988d709ae2962274c77f1535114e217845288cb2404259868312ce13a42f584648c9b1bdc35e43a398da31cc48883a3095a235c65043a398da31cc476890b074624a465083d88433240421482188c7f07bc03843eb920a0f6c4ae4081920a02041b441f992120e2c02281f907d5))))) (q (q (q (ReplayFast.packedGroup 6 0x133c2c88b31096d03c64828b6905da016c5d28c250e52133c3ee821b0a2e2b9c17d85a508ae0e8a06ec06b1202244406e8611121d03765468797120613745ae890700ee2d4c3248b93173e240453a8aa303de24445cb890505da2da402d8ba5184a2e6c44a868d189a1a0c25984d700d6108c66f890d19e200144848c2f096a1ca46508d0f01ba09b4533406b920229d458f8aa3151a1e5c48184dd16ba241c03b8b530c92243463f8cf1122200144858c6d00d6235c16e8d0f194230bc66f8b93161a22545cf81ef0d1a055435c82fb013603c41e98a030a2e1a52035c90b0db231fc6368a8d1206240453a890700ee1e5c26e8b5315462e4c0f78b5d112a19245cf868d0d7223ac687890f19be24445cb890516d20bb402d8ba5184a0bd404d844300d62404488890b18da31fc0028909185e1ca463983f10686280c32e8ca082e3145c2d2407186fa17d43d04055921230bc25c400582ea001409a890100e224240b8890712220154377890c82eb01540ba8321121505d6487817505fa065411c83cf074d0656480805500e22424483890502e21224486417580e2242402a89051202241c4888171091224320b8c055120e01dc48189010afa001409b857e81ff244446b839681e32b9c22b85df19bd037663f8404815312cc4a14071921a01c4480805501521bdc32b409b98fe1b644f94071921a01c4481890109160152038c90712020154319807680ab243c3f8809b1212015448388d712021fbc48684e900e1026e480809b00aa241c46b8005026e088a04dc90f0136240c4808055120e001409b8b4d11ae0e240fb86ed172e240c0028905026606a204dc90100aa1fbc486890711ae13a4038c4290d06259c18c4063951a24045518a750f09016e4808a75070d0156487805500c624243f886111201015648087f10072240448384b300aa242c11a80630a16011c484837f03a60b8c48680051206016c4828b670d3628ec14a807102720bf41e787c101360c4a038cc1b18622e4c546879716a60f9c26e8649173e2e4402a8b5b16e22a8c4808a7504162d7c61180f10fba31b422f84190bba1ae463f8bf705f632846788a031a1e0e7a031ccf1120e01c434d85b50fe2001448080dd12022434207806281bb2614326862a80c7343c48380710d36240432f87db151a1e5c5a9845f18362e4c20c8063185e239c1f380550fe213743248b9f172230ac2598a75154624341c68ca118fe242c63682350db2065460588eb13e60e7c31f8a0280e3018c60d8c2f17261e5c5a983e709ba19245cf8b9100aa2d6c5b48b71120a0bb45c08c2300e21f743ed845f0832239c61587d719422b9c22b890114ea24341c38ba5094603fc68784f5081e0372031c9010fe205d448089070fe20014031803900aa2e4c3cb8b5307ce13743248b9f16b600140b881a7026604c40b7864110f9069e5b38b71120229d41c38b5f1836117c20c85dd18462e6c626890715ca2434212840f18361f5c6788c7f121631b436c8bf713e60f320bac039120505c602a87f11202241c25981f706fe074c4868005120a04cc098864117560e541818b9900722b9402d887d049e08d41e28919034d047e36b88b3134d037663f81b480ab001402a890701ba240408f89050d3204dc25f8c26823f240402a8907000a04d44888137023e037441887e311ae1c0c25f820d091e134c261411f800a24344838055026a2404488813711ae1dd416c84bf0fde1ec43f440dd82e2001408f89091202240c4838137121a015409c813b121e1fbc59c80dd072a01043f38231121505c608f8909121e240c4838055121a0014417890507b604cc09880ed039e07e41b0411f9206240448380551252244448782fd000a04ec09c86fd0702240425f87ef1672261437b86cb0d06086202ac00500aa240408f8135120a241c34c81370966309a08fc90f12060e0402a82fd000a261409a89050276241c486890103c62504496800110b61a0c29c8547152a1a6c61b4063930a04d4482868312e612cc34d8c3680ab240408f806312122a5c60d8b9316a6241c03185b5151a1e5c58f84dd16b630bc1f38649173e2e444808909121a103c6368b0d0a9e0ab44858911023e243c00287db08be10644738c2b154629d4259869b0c9a05d44988071008e0e04639817100aa183c25140639202018c08f8005026e241c34c84b3184d018e48189071202047c48780411216080c0fb838b1222001434d86bd11b607e435d806315e9080e480890d120e047c2148859121e12cc498872f0e722b9438f411f823e244401c8900823f2404486811f1212080c08f8909120a0bb45b48b9316a62434551890114ea306c546879709ba2d6c5b88b811846082c5d28bb90ad6128c1f385f3173e2e6c228845f08321774626840f00a9080e207890a80ab32846878054823f243c48082031202244408f861118d9080e48886111215047e6878c1b172624141768b6916a62a343cb8b1f09ba2d6c5b88b8118462a8c4808a7504162e945dc8c73023e30c41f385f3173e2e6c228845f083217746268ca1121a02e436c832e835307e457a411f921e24340028905026204cc50289031202241c08f8041072a242c11e842910b2136446e8606823f240c1c48005120a04c40998a05120e2e6408f820318d9047e0028905026204cc50289030712) (q (ReplayFast.packedGroup 6 0x10c3f8890e8087010c0ed8905026a243c17e8005120207b401c81fd12060f14042866a8433316c63b8c82842f1f6c60240f18fb603c2106c7db1761080e6368bb083b7076c483869b00860014480890f03da07f6355890683b71fc448741d7959e10520e7c00d03ad07266848c42836b341c62141b3984a2e6a0d6cd0f048506a6687825e830b343c3da417598560bea0b8c8e905f5057e35c82fa82af30ac4754143985623b209ec8e911d90436086880082672f7c400411f90062d3a07fc80318e903c652e8c7481ab235c16140a9991a243a047c605122102060ab890680ef056c0fe4073842e2422035c1470285018e0a5818480bf1124222405b912a111202acb0d0145010e678800512022444035890700be243402188d711aa234c6508d0f00e6240c66f8b0d096601dc02d88c50d36124c326850318b20e6c6368055120e0014488804305ba01da02ac9091262134421a8c2f120212cc53a8aa30d062a343cb8b5307ce2c7c26e8649121a24440028b930bce05d444a8b9f0b021a3402a81190af215a41d78c73115a1ca429b84b680b72e4c54689070086001448888d7121e07b40398903161a017c5a98aa3120229d4051890505da2da4031899b0f2e2c7c26e8b5b07ce19246068081185e260c03589091022117c224868d00aa03b403b82d30966337c1c08d0f19422434678805b184a1ca410d83db046a0b341448285029e2af419b83c50606273404789110846292c08f408f8db231b4639832f02e212b2040c077120e244402182dd000901de4808907096601cc481890d00d6242c47c890900ee24c421a831480ef01ac0398903120e2444021890b11f230bc46b842300be31ac5468b0d16a62a8c4808a7501461e5c1f38b1f09ba19245ad8cdf1a1e328422f8cf1120a2da460682ed00c61124222899b0d7205545c9890b102e24141768c6b121a2444002890100b61ca463984ad142e0d62039c9071222010c48084b30d3e26e4613404380862444486890b116601ac483876315ee01cc48189010966001448781ed00ee020448888210606240c48281370c2a25c457983088103252c312407792222434021890b116601ac483876300e6240c4878041121219cc3098615008901ce0358901120e12cc34f84091222010c4858763121a22cc03b88210d0615f4039868880ef01ac021890d1202244448588b30ec6215436b87f90d5901ce48588e5083a172424d82551229010e021890e80b72a34586854f16d22d4c27c404380be2d4c0218a8d0f2e13745ad83e70c9230bc002845f121a241c0358901154629d45868077014624145b48c0d05da016c2248445133601544c18b93174a3094394821b00e6240448384b3122201ac02189090eea0722039cca11a1e240448384b31222135c035890d00ee2414341804312122044678838d1392259c02284650bd6123c636844b17ca0354639846b19be0c341ec404593920c12021c043120200e448840439206241c4888cdf008a04dc30586150c260104687804300e625fc4888907008a182c002890512060104021808080e7017c5a9879709ba2d6c1f38649181a117c2248b6916e22414176805b13361a3463686b91202241c486806b19e224440028af3172625c45d28c25173625a40398c73011e00745f583d906163282047c005120a02061698ac3176901ce4e482568087240c00281ed044a010c171847a808b241c481804112021a0c002805f121a01ac225807701522414078890301da144402286d306fe013c1698ab10ece316457a8469092201cc3938261036602042f1808f02bd01de488882d0e8e1de40ed405f921a06a44828901122201ac25889070cfe17fc00288b5121e03fc0f68203120604cc48081a9122201ac48380ff000a243c0f688b5096219fc2ff89030702154403b8471092e073c5798903120a07ac5a1805f0aaa2e9a02fc05f120501de48380ff000a2444481890100d612c40d4890f070206b40da8a8d14ea2a8c24f87970c1a2e4c5cf8905163e2da448b8b0d01da0b4c0f68c6d00ee001407f8ab680ef24246178155041a01ac4088a8d120229d4551849f0f2e06a43068b9f17461a3435c8cdf000a241c48780ff03da32846878b69120a12cc67889110cc61bdc09e86eb139a2e6453388990ad20d7c03b420d95e60f6c11a814f05120b32099c381121611c42a88497039e2bcc3208ba714e61b4c099808505120a040848b0709dd080e48084b30d3e309a0e7c6f712e204f45cc8a50836b24444f483a0835b24040d4891100d6241c07f8903120a001448780ed05a607b4258824f0ef20b344b88af307b60a240a740ff80d6241c48885ff000a24043ba88d701fe2bc42538c4b18b2240a0d4c90d120201ac483869b1222231425884b30cfe17fc45a81a712e2105a0d3c9110ef220841d741958b9a114a0baca8d154607ba078c1ad047903762e585cf103901ae03589010072244203bc46318e501ae546879712062c7c26e8b5d120e01dc5a98649121a31fc6788911000a24045518a7500d6037446b890f1a1e23e4650838103da24246178cdf161a2e4c44a8b9f03de1a3402a898301e22a343cb84dd16ba01dc5a9864917262e7c00288f9185e240453a8aa303de260c44a868d00aa108c66f89091a1e2434488869b06ae197c35e864d12e2299c09e8b9914a2) (ReplayFast.packedGroup 6 0xdb20d8c7db121e0a9c0fb8c2f18362e4c442890d081e2a3c3cb8879110607ec0d88b5307ce099c20c88e70dae27ac5b28ca104b62a8c24f425b8f2e2d4c1f381f7185e306c5c98007118a31fc6788649173e0bec2f28aa303dd06c62bd890706aa1a6402188c3118201a40d8825b15f90c9e4868043054e0a8c16a8919071e21e416b8907121e116436b88830e9a214438d8851084e159a151c907121e0a9c1c7890d08b21b5c4698043054617e4193874d10a20ccc52f83df0e490c9e483890f054e0e3c4868459054617e41938907121e0a9c1c7890d08b20a8c2fc88d309960ad41dd432791a6010c52f83df064d0cce1a5804308721a6446188c1013e191c202857d0c3a092415d897906760e5437643278dae0eec3a589fa856b201c193882485471a6402188c3118208d4517833310c6107c02188c5046a28bc19988630f22182415186d70872234c34c88c311820f740fd82b503da07ec39589fa856b094415a84f307da292432184fd09fe199c330858d064e16e429083c5016d107e50d85930f96191c174856d104a2ffc1f043ed8872220c0ea89d300ee12ac4b8833f018e108444f42b589960ad460184fc86671e4430488c50546010c11a84391106234c34c88c311820f7422f81fb083e0ba440385090d661ea4265808700ee0fb4283897106660f8220fc4390d32159412882b103aa1d2c2558a490ab2107c27e86670b8d117e11a8a1b0f960ba42b284fd03aa292222cc6d7008621e446986cf08c21e9c11a8405008610e444188d3118623041a5874b100e207c2bd885912ce227c00086fb12f61c9451283a7015231540838158880b010c51784390dae1a6446188c10afa216430e83bb10c61d344bc83930b8e211407789630602191c17f8c5507be10121ddc8c31182187442c857d0d32010c59b85b907c229fc57483bb14be0f7c213871688ab1f3c3e885d685bb0b74200438d983630bc63f8c6b0eca057c21d88fd0352100412981b50e122b9c4f985f707190e3e4838699136e23ec1c7890c884b104c11e438f800e26dc2bd812516110a9e483857d054d08ce119806916390a9e4838699136e21da12dc159095615f434c8439161225e436386c313f60e9c510863d0e7d08864858c6b0c0205540d5842483bf2e24635890b18fe17946028175071a2ec45738c830622115c1698bc91532323c64882a70a5e2cc41c74007808608844818907110e001c0fd81df121226dc37e86fb121e0bf41c08a79125a041c0848bf1153e2364485810e8443221c43d888b0f12001c0fd81df1212010c4db89070dfa1bfc37d87cb05d210e444f83fd1436242c0874007920e001c26588870cd1001e486888b00862164487822112161b5c0038887136e0202003ca5f04b6241c485835503be2424443887b1116230c46089b70e961d343608029166e1a3c338843713a216445458515000d096e4ee84370b4216544474221910e243c17e8043136e2b2c09d81390102290a02cc0590441077e0ef89b7110e02020b1c0c302c5077e021825b121d05860ef879c825701ec0cd83c102c1048e095812280d301a44834453961a0fa459389030abe2c745c9854f08f11146487890708a217fc09b824b0d61114648380691206241c34f84c912c1113e59e861d0faa037208fca55023d113608c8b451815047e6028bcb023d0e7e58e839f1205112e19d89e28887026c1c64185830a149c20044258876108e4f988fd15ce06a438482f508010e362f28c7f071908860268220883b29540b88bcb17611056127876b132910264f085490b25101615882bd0e49036648686d701b201fc42c896710421ef41e641b18aa219f40d843df83f61bf42c943d98bca0bee48487db03561d944f982fa87a724344108a50879b24845ab8366878f08ec50f862086f3274c51288b686d7243c1b5837906c90f162158a7e837f242c6368bb1037d0e9e28a83c6871b0e340b482de862331ac48588a506222b9c4658aff05a50e8e4818a2106da0bcc1fc43a1892623144fa439f961a30fa1cbc9030b9a266216fcc7f18d6242c4f982df09762d920e4c1c919e228421c6cc6b17ee17941c4cc6b121627cc16f84a50b1d0e1e607823c86c3203460840a7814e01e21afc37f0f7d0d662138616868731fc36c8bd6865f284c518432192161dac08784810eb10c665dd8c6506210c565518b0d076231a418a420b95462c346078baf04150c5655183b11139082e5518bdb1902082a189c44d0a59048e091836884bf31ac12f890a860b1b6463f8c0501362b9c22b8bb10609032606481b4844730bc4c18222861b18c418485ae84332fdc0af843b11fa06a42008253036a0864384430b97620c262ea8483032617ea17dcae717620bea183c8d70d110c166418a9905a50bee6418a9908ae0b4a17ac1b504a50b76129809b05010b4e5fc89130352100412982ad8392337c508429597021a9c11e428195ce09b638481b484bf27cc16f86311839002e1ba800a84af2d84005425589ba2d82121c9c716c108f656783df18322d7a118c4b3171d064e2ea8459032505ee3b1817b13e906fe4528403037d080e4f98403102e080a10ccae713e60b7c3188218844b2da448282ed0589088e48487db02ad085e617890914aa085a0b8cc5b18ed04f609e8b5502e1086e2ed87d90bad076e61785428087))) (q (q (ReplayFast.packedGroup 6 0x19245cf8c1b17221f6c54789b7010232844838007118a31fc67888c3118200741478beb11fa065c4698879110606a42008253036a1c2457389f31816301463685e50dae08f44d383330825065e486801d17d6337c48389670fb626dc0408ca1000e231463f8cf10cd213040d4840104a606d43848ae713e6302c636820f021e2a12086c4df162a26dc0408ca1118a31fc3ed80a3163e010c481806916a6002c5c983751546271c3248b9f00be1b646178c1b1722055c66f843b121a08d416a800719e2065c486890712ce26dc0408ca11546010c051890300d22e4c00388c518fe33c446188c106aa043c54281b1121a1b5c66f8b5306ea271c3248b9f18362e443ed8883160a269c4f583330726043460241b18cd21304107419798da1d94182809b0bca2b9c38489130352100412981b50a2e15bc212410d83de1792085c077046a26dc040824681d307bc11e828f13f1020648388d7010101de11a80a312060e0448380430996027c33488d700ee02a40f5810703d101de0518043120601a45a9800b17260dd455189c70c922e7c48384cb0cd2235c4628235145e017c6178ca1110621e444288d30c8e027c36c869b18fe26dc1ee8c1b0fb6259c5c881570216231463f87db0146010c481806916a6002c5c983751546271c3248b9f120e132c33488d7046a28bc02f86d9185e306c5c8815712ce32844418879110a234c323809f0d360e040038cf1118626dc1ee86f70b02236c1b181fb124a216c074833503aa01dc0d1836712a218243cc87950381042e20b87770d82243408680ef01d211fc4c5810b124a00044fb8ac905d20d9c26c889f0c12269c21786e91495043648688590086191c04f8381000e231467888c307ba282419a898b072a07541be88f500ee07ec4ee85a1086d01de3ed8c6d1816026c5738457121a337c03b870906ce244c24681a90a8210040e582f481bf231411a86d91726010c051890300d22d4c58f83751546271c3248b9f112a241c34d8381000e31fc67888c311821a0c5cb86bd0c9a05e44698ca1015228bc61787db0852037c32388db06c607ec42d810d0fea31b429b82b5047a2c3460740df920e028c4818381118a010c259869b0d0619340bc80a908521f6c11a8a2f185e32845cb888310f2197c16a86d9172601a45a98b1f06ea2a8c4e38649173e22540038c7f19e2267c58285930d1608040ff810d18da0ad406f804300d22a8c4e38b53052e08f45868c0e81bf28745c089df16ce065c03786d3124a2bd406f4197846a137c49c890d09b226b442c89d0821b103c48640d9985e1f6c0058c1b0832239c1ba890d19be1b5c4f584dd16ca19240d58b9f08761d941c940a38362243c153819703da306c5c98b0d07d21e045ae826708320eec4db834b120e15f43ed81f7185e07fc0fd8ca10d32001c4628c7f008633c446188c107ba10e435e8967151e028c36c807b05aa2a8c0868b9f01b2067433e8679142a07bc360864713162fc415a837d110a220c63683450c120d9c01b86bf13f6075439f886312f215d455e40d99726241c2be86990d7a2a3c58683e90f022d741dd8043118a0a9c487819701462a8c0868b9f087e08d416a86d9136e07b421c81b11836099c20c834b0fb607dc61781fb1942001c63f8cf1118623041ee83e10a12036421c80030afa1a6446188c10856243442c8ae914fe26b42e785150475036605b80cb09fe021c316862716ce2dfc1a383150d822e0415889d3056a218c1488c6d0e7e2c042dc40a39216241c2be86990d7a2a3c48782a7032e07b40d881f7185e1f6c60d8b93161a0fa43c08b5d04ce106447383bb1942001c4628cf101b22d4c3248b9f064e2a8c05141b18362243c1538197120e15f434c8b0d0abe0eec3ed8ca10db22a8c11982a71942337c4628c7f121e065c0f687db03ee30bc60d8b93161a0fa43c08b5d04ce106447386d9120e15f434c86bd151e0eec551810d173e2e440ab843b121a07ec0038cf101b21b5c0f789eb0bca30141c9423398da08ca0d8c90b03620e3a119cb930d7a2a3c1f4878116ba04345cf81f7185e07b460d82670832239c00388c518fe010c67882b50466096a0d8c90f032e07b44858c6b03610e4e5b28bcd08450b1616282670c8a2d4c1f3432799be243400c801718d6242c6178c7f071a285c5188aab08662e0415a423b890e094450f823b095d065e48682a7120e065c50d89070d32010c153819705aa08d42be896710b215ec4db834b0872230c46088fb0eee221443c88830d820b341748825113e1b2437d897b13a2186c43183a6832f241c2be8196856b306c47383d8832f242c0cb42a390b20e4a0cbc859136e0d2c48789070d32010c46188c1032e24f45f884cb0c8e22143bb843905461b041c9419790b215ec15389070086230c4608967071e2a142c982db08c2065c19388c9166e198415a43938fe61cfc30e886312f20e4c2e3884515b9065e42c857b10f2221448386990086230c46089b705b60b5c16a879d08c2242c3c78263064e181c37d81970db60ad459b43bb8a4610e44838699118623044db857d06962e7430e88630b8e15642e9890d10821d4c616434b920e234c34289748667188c2918b9d0bc221042e941b1921a216436b890706aa243c46188c103f607dc4f581b108da148c5ce861d10c61d341c984071086) (ReplayFast.packedGroup 6 0x7c0214099808601bc04c81ed0c82078a04cc13505fa2b2c4858be7008601bc26c8381013203cc0e881bd072a070c1bb8179046e0d34021806f05fa04d404c81d1072a0f4412583a9075a0be449540b587020bf411b409987a20bf40c6406784961f2c17484fd09962c242c986fb0b55002648380090d36242417e897309320d9442d890d08fe019c486890705fa0d244b3808506ce0dc432081e280cf241c34d81fd120225cc1e882fd12062d640ac881510ca019a042c821005f2e2c0d1400985fa24241e88907005e15b43b080091206010c21c869f10c621942de80678692241c5ec824b0f960ba460a890d0dae22cc1aa8bd9120610e453785cb0d3e203c39982f5048e0b6c39f8593108e0f842cc8832809f241c481843914de1a7c17e88d7099221dc1b0853b113616641194009805e241c484838305fa1bb40848107026a0f44076898706ca2f640218b830f761f2c1d583ad00860f4417e800900de0b840f1891b03a2040c1a0402f805e01bc021403f961a0ec2017c909120e00bc1e882fd070203b450481e2805f240c2be8b58803f241c3f88bd9061224140278137005e0f6c00f402f921a0c24482806f005e2414073864107022bd41ca86ec805f242c11a82d5101a0c2448289070fe2013c30986150e0e04dc186800905be0dbc017803f124217ac29880670e4e0ef41e083af07ba00fc485807b05aa2414483838101da067c07a836905d6011c21c811b0246011415b89e480cf0154485807b026e09941308067053e0a6c26f84d9033606641bd816301c21afc0ea8a77066d013e18687f10612241448388d7001201bc16f88fb17ca19041c080ed07b60e540a7846b101a1a7c0438505010a047408a804f0606191c57a8023121a18e448582d500f608d405a80f503360264090814104c90c36184890500de039c32081e286131fc418488d7120d0c263f882df0cd10bd629f890285bf132448342098bca082216ec8b30be10b3e30983fc817f24241bf86b6816b02fc28980b4807f028401f42bd96a60c320bac09b05bd055e48487db185e306c63f8b9102ae05d436c8556856b043c4b38a848437115410d87d50bb5086e22a821a85630c8c18d8832854f1dd448842918abe240a146c05516a62a8c4e389df04162d7a104cb530411096e5af8b81031e1e1206ec0dd048f242c36a8755111108ee481857d06da2884218844b07f108ce48185730b8a1d8457d8a20811b099450a808d1501087e4ee882b0e3508764ec813e841f0d24367420997620c2420e41e990221ccc4eb856483af1ccc15e891882f324ac59c885b15761e820b2c9fd02da1e2c1b6885b0ec20d72034c069122103f648282ed16d22d4c34883e70be607a2069c7db1815030e1bf88f480d3001c4334061922222cc5428aea80bb06744ba405580d2010a028c235145d00ae1d88903163a157c1c3400780aa24243a0890f00aa242446282e303a6001c481838b00a2010c034821d03f20f740e083f7147a0a3404480fd0466075c3af80c301a6191c57a805d00c205940ce81790d45001e483869b005601544848043136e001c5f7858b121e0dfc32386ec800f00ac48680551212083c0038043047600ac4db852b120e1a6c486805512122314171820f03a6001c02188c311820f744ab817916d61324485890f033a14c452d82d506fe16143398087043e141c27e85e9175a22bc270830f0fc61f7c26c8209024e0b3c391423b8ac2242c4598b87135508ce10e805115a500ae486802b11ae241a015c90f00aa2424171804307ba28bc1268249046600ac4c58a4f012a2ac2119c90f008601544848a2f046a242c0fb8879110a083c242859305b6118436b891910b227442b38a8b15b1083e4878055121207dc1ee88c500aa2424181835f0ebe293c1bf81d305c6142c42486ed005b025401683f683d30ec453141d785ee2ae433740e385b60b54071890a83830e041808aa883632a8c5a9823d1702104c0c7c18f0749065e3a883431145043643188530f45042e0ff8ac881c7243436b8bbe81bf2d9c1cf40d996a61a441f38bf30c922c744818b0d0abe303c0eb40a3985e0ad203bc06f1351015648780a30086240c0348b5306ea2e4c4838007118a31fc67888c3118226dc1c08aa3138e22543248b9f0102328403b890b18d60104617890d1166015426580a1013e191c33488d3110603641c081ed06b60d94083821110d1036620787db10b21b5c54789a713a20ccc0718aab03de0ad202ac0a300862e4c551890700ee26dc0408007118a33c466f890d120601a45a9800b06ea271c3248b9f1216010402f8c6b1942225463f8a5f0eca103c3ed815f151e10ec06c801900360c9c4fc805481b3243436b885919be0e4c06c874f084e0f7c16d871a807f0804084803e80ef231463f810b0fb6028c58f8043120601a45a9800b17260dd455189c70c922e7c03b89b701022f5402f86d9185e306c5c8815705aa08d416482e505a2037c547807b1942001c6788cdf0876043400c801b052e28544fc819b03322c340f7834f174223f410b81a905b904364db80811942231463f810b0fb6028c021890300d22d4c0058b9306ea2a8c4e38649173e01dc5ea805f0db230bc60d8b9102ae337c21d890d05aa08d406f8a8f00f6043466f890d1726010c051890300d22d4c58f8375138e)) (q (ReplayFast.packedGroup 6 0x408380430de61bdc00189050d36182c003810f11b22d245848893085e04841e789f71496269a038c90700ce242c027804112120e0417e8003120a02b448688590dda2ce44c2837d0f4214cc4b380b507a601c44498b0903b902b64868003120a001c02789070d36182c12c8043013e01b4043898d05e2019c48580411212003453c896706e20d2445985a70dae0b744ce822d079e0a0c12240678086000c48289070d36182c05688d700cd02b60568933121102b6056800306122412056c07b076a047411f82d504ca031c088809f0d0202b411f80c703fe2ef2056c7cb04ea09cc1d4890d17c60004483804f00062414003824501de0c7c0564121920a121c4ad8634822308fc063807b076a047416a8265162e0b244c2827504ee0ea40888680823b000c48289070d36182c02780070aee0e741cc80bb0702010c11c80c717c6282408581d1131a0974524410390b2040a08dc3f31611013e027890c80cf0b7c47d404f80062414483860b0102240c4838003120a1a64027890b0472010c2bd8933018e242421c82fd079e2b345de813b0272000437989671691013e48388b30692240c00189050af6001c30586990696046c02788fb038e235c46a889304960f3c33c890502b20bf402189030afa1a6436b8859083610e40338121095604740f687cb05d2274c44f897b0475047636b89eb10b212ac3c5809906da0a8c2d0811c82432414243854104d6103208ec8471401019e0fd8a61091a019a081c4270c0d013e001890512061a64305857d009e054426580430496040c4f780c703fe2ef2081c4cb00062414481811b11660d242bd810307be058453041038086132c001890512061a64305857d009e054452f86d70496166c449811b11660d242bd89eb161210e44bd81d70205013e0018905120615f430588b30692001c330804f1155046e481857d0006241434c860b0af6242408d88931042021432784cd0d69046e4848003120a182c02188b3000e1cb446b8932822b151c1144111813e04b2079c9030d3e06ba063c00f002208042cb40bb861a010a046c0b10119024e3c08b1d1726153c11e4085920e182c34c83ee802711440214003826a000c021801303ee2f82027c823120e04544108b088027000c171824b000607dc02180851786241c46b897310be242c0208903111a18541908ac705be045434f804f121a0bf41e881d30b0a25f40f88299170a1f040778013012608cc03a8a70810b000c0fb890711ae25cc42f890b0082240c44686150642013c17e83d105ee0b8c0098a4e809f241c001885f1216010448181f712e6235c16f869f111a0b3c30a8af903a60b8c2c280bf101a0f52009c9070006217c485804103ee25cc1bf80ef01ca013c05d400984d61502001c9090026240c48380090996010c2be8115022233c4432869f07c22e4c5518bf3163a090c57e8b530c922e7c02d868500722a3c3bb855f0ee610e442f8c6b121604d40428ca1121a337c2ec8859000605644ea8c7f0c0206ac586843b005623f40aa89f315ce1c240da81851a06284454c8c8303b62e845598bfb0ba602940c48a7115f5000e0098903120e002426580430afa0454088890d10b21ddc48488650d3e0f8434285d919be33c45c98aa317e62c741218afd16a619245cf805b0072157c21c809f10be242c63582ed026a021465083d116d2277c5c0815500060df419f854708fe1bcc08d85b10a0206dc2d440039726004c00489070996240c34f8afd16a6217c63582fd0afa0454088890d10b21ddc1f08685018e225c43f803912160d2409a808519420f44001815312a2004c48189070012132c2be81150d3e0f84484885f121602d42cc83f901de03ca063c0131206241c00484cb0afa0454088869f07c21a1457e8b530eee00e442f890b18d604d40428ca117260f4417e82cf0f9219a44408615121a2164001c903121221942be869f121a1764001816902e605dc2a683a31075000e66f890d15462fcc58e82430c922e7c1768b6913be2e040aa8909120633c4432838300b615f434f843912f2157c021811b02da000c40780ef067a03dc2f1818102fa249c04381b7074e13f44258735134e1b34063411b96d22a3c17689090b1e0344586843b17a623f40ed831915ce1c240da81851a06284454c8c83114a31fc2d2881105d62fea08ac89311361f22088c9070026240c004869f0afa0f8448484390b7e217c48585990169002608889090026240c21c89070d3e217c4858349010a010c52f824b00de24345f3892503ae164c00482db01de043c070815301e504464848013120610e4483869f10be242c1a4808500860df4075857d14be092c4868be70dae075c07986fb104225ec4f581038746269a079c85f1216243442c86d70026240c483857d026a2f9c484896708721a7c02182fd16122c4c2f585e70f9206744498437134e152c299833b14ca2abc2a940e796122afc1b340e1921a242c1a4810f10b2083c48c8a610e3902d64868859086d02664f589ec810b217c485890717b22422009c90901320212006c043001a004c04f84a0810b0384021824b00de042c1ca808500860e04054408594f2010c037839503c60bf409a8acb1216243436b804300de2f9c1c0811102f20d240428907124a16b405a837d0a6627ac21b8a4b12ce2c2444d844081c3) (ReplayFast.packedGroup 6 0x11e41f280e112162a242c78ca118d61f6c45c811d014631fc57081e91211047638687110e1e1bec37f890b121a08640918467137d036e4848055120601fc37d89070dfe15f433e81130a8a2cf42d88229120e0154481857d02e6243203fc22900aa240c48383e50cfa15f408f84f7037231fc070890b12121a7c1358cf1008607742c78b93163a2a8c5f982570abe090c5868c0f02662e7c1e18ca118d61f6c52f81a901c2242c48480551206241c2be807f03c622e4638867d167a047406d846f14421b740c0890c83532c2405181a904ba24320dcc0e1121622e44848055120610e44088ae10cea146a08fc5511219044e02a8903120e1a7c5848b1281b70efc483867d00aa240c2be83e5121613dc310844f0fe611da03fc90700aa240c05686a1023d01ae48588b9120e31c433e8055120615f448680db00d61b5c03f88590aa21ffc2338c290c420ac41528112835b30140dc40f9985e085c52a81b881c3241c02a89030cfa038407c890f05fa038411f890700aa240c33e81ad0dbd03e663886de81c3241c265804301c2004c58b823f121e0bf406381ff01f1038602a8903120e132c4848043098a13044d1843905aa14241ef890d120e31c433e8055120615f41f2890901c221642a887ff078e0abc25586d1062e186210fc32b043d0aee636890b0db20342125cb0d0a9d07e64828b690ae105264ef81f8816701540a4890281632c343b4854f0495023603d8189016229c41db404d824e0bbc0464031809a00c405941f997262e0203bc0ed008624241ed81f900ed0a8e06284e301650a060ce86de84df30bc60d8157088610ec120426d91fa09b2120c8fd048109b613680008497277c14a40d3980a034c2f28c6d008230ba124c09b04830a04000421f836a0002002c21f000902360468260844b2b8440882a2835b24dc48341a980aa114a000c001035a06a205cc0b9094505764da815d122105ee003817a836313740d840e385ae038a10cc90d079a2442101c05509b507ce48382cf1221036e06d89108217092408541b98406026a08fc75b1221037e08f8216818710740ed40a58ade010a04ac2c504490196324889503e500ae12482350576019412580431316243c05280431546092c48382bb121e191c34d8b93131631ac485800d057e01940dc80c30b3e090437b8b1d02822c3433e80390abe2d4c06c8a8f0056306c5fb8691007e2d741338b9308321774607890f06fe030c04a804319e2194c5278b6704fe09bc63f8c8f035627cc4868ae711960b4c66f8a990432320c2b78ba102e102960528395070223d2052c9070a6a1a6c0068903014a309c54740a59212010c006890313aa31fc21c8b1d15461a444838535007e2d7434d8b9319e231ac48582bf0afa2c34042820f04d60b842af816302b225e40568b5301b2180444a802b088a06ac0aa89f315ce232c1698a991906076c25b8ab30a462fec052864b0d2e037c5d242f78a9a213c51942df961a00aa129c9070cfa3112000c0010801077e4858b9317e62c7412b84190fb6239c483869b02ee078c2af826b184e02b45a98a8f19e22c3406c809303bd09060508903121e0aec1c086ed020e0fda113c2e90fca0b1a0dcc2410082240c34c853504a6092429a81ed04822c341f48041164e2d7458e8257120615f434c855f046a31ac11382bf172600344c58bf105c2153c5518c2712c2058c18080ad026603645478b530892024c34681b904820104481800d03da09244c5830104fe27541718a4f07ea00b455841b998fe33c40dc8ab106d6243466f8373012a293c13783cb07ae323c60381ab174210ec0d98c0b13e62b9c16987091532244c64181a9083a100461880010bb206d2129ca5f04560b7c47d4241846a242a000c25300020902175c9110c2a196a06ec9110b9a0b6c45980dd0f49046e08d8910856b0ad448840b5816a2442042c08512210b7616e8910800f001c48842e18696244215bc41512210206040891085470e84488429f860e24420bdc17b122106b600081ac808b0114488429b8bda244214cc9c9122109ae57e891084bb161c488425986ae2442123c61f122109165908910847720e44884239867e244211bc773122108ce5ec8910845b26c4488407f80fe2442114c0010fe1083e450891083fb199448840f9800203e20f1c355122107761f08910821f043c488406380c624420ebcb871221074635e8910838f17e448841c5937624420e1c919122106f62cd8910836f2c5448841af8af624420cfca6d122106364ff8910830b1cf4488418193ca24420bcca85122105de334891082e7180c48841638eee24420b0c461122100e601c891082a311fc488414f8af224420a0c5e7122104ee3bc891082731df4488413590422442096c8911221048e3b8891082431854488411d8ede2442088c8231221038645a89108177234c48840ad91aa2442038c9b9122101b630989108097012c0e240678f2e18342f9856307ce01545a9404f8d2e111a006c4cb120d00264828487001218d2000c001121d000e482869b091a18d2000c04f0176010c033890b0692000c48289070d36182c027800705fa01044848071170600041b8809f001a01b40438967131a0f3c55e890d01c2043c0ea82db06ce26bc4f24001921a019c48586d7120e013c020890912ce0bf403883951166)))) (q (q (ReplayFast.packedGroup 6 0x103417880ef0b662a2c48580411212007c34d80b50872024442c80430d36242c020890908720cec0d7826b016a0a040038257003e259c36b806102f20dc40a98aef0aa6227c1748807000a24f401582cd03f612a4390836d0b42045a048c04305ae07b452f802b040a13f2002c90b0dae095c002842b084e1684134810d0662116a02acb1f0086241c487801f070201540f68a5f0152027c0508647020e21a4108894080ab242c483890d120a09ac48780411212259c678805516a62e4c3cb83e709ba016c6358c61173e1d9406887db183602d4617801f19422d9c58680b10a9e17945d8821705f22b9c251845705a60af463f825d011e1174048815e816b09ac00384c5098201840874091885e24c2046c90504d6001c408880509261b8c0bd4077920e241434d826b000e07442c08583012224340218077121e191c046409192160964030890c80ef243c0108909120e2414487869b03a21bdc259826b184e240c03b86f703f60e04376407780ee0e041ad4077920a241c34d84b3103207442c1858100ee05a40b689eb0cb21b24048408d80862414483869b0966243c0108909103208d416a82c503022c144cf868b00ee2432040c28d032501de42c8907120a1a6c135800708521a0c37a89ac8043010c4838051003f007c481857d0456007c4818021111901ce54c8170809b05d40b480f08043010c0fe8909121a007c481812100da120410e86c9026a2164123857d04562b1c264826b120a04dc487837f004202d40cf87eb03ee29c4174829f017e07942f14021808604dc486801f120604840368481043a1b2409a82330afa08ac563826b120a242c04681fd1212243c1bf80210102010c090806d0902243400f8903043a04d426386c51016243c0fe890903ee132409c822b12160b540c281d50d92091c2be8ac704d6241409b804d12061a7c0238043121a2164481857d09fa07c43d98a2102ba1714299823b05e6317a026c21500e60b9c15c82b3009a0f0454e818714e10086487890903ee008403b82e3017e0da20fec043121a007c481812100da120410e818503aa1b2409a81390466091c2be822b158e13241358905026e07f454d8245008a242c16d8235011a2b541ed8b7b15a20ae4029413f92061a7c2be83f90a7a16642ce82fd027d0a7e484837f03a61942149c55f16a62e4c1258922852331fc34681ab13062954177408190160a4400f8903098e08ac5b98703053d01de1ed82350525007e0218081120a243c00f8076849323f43b28248810309ac040430d87e20d0c0b840d781ae1e82185c0c50d0d083610681b3089a085a09ecc0502790c265a9830b018506060d4818082bf06a40af411d83520472175c1a905d5036e0d480da81bb06a406e411b8352046a035c1a900d50ad60d482b480d306a403440b5835202d20f9c1a903e502160d4808480c306a403042dd83520b72003c1a9000d0b860d482e0856f06a415b422183520882183c1a90725028e0d480a2860b06a41c640818352020217ec1a907a6244217dc1a905f50be60d4831085a706a416942ef83520c1214fc1a9053d05ee0d4817a81ab06a406a8910808b06a402241a78352069a16cc1a905b10b3e0d4839a858b06a45e0408f8352023a14cc1a905310afe0d48a2284b306a412c42b183521d1a123c1a9048d09160d48244847706a411d4239835208e211bc1a9046d08b60d4822c841f06a410742ad835229f2092c1a9024905760d4815c83fb06a40fe42a783520eba0eec1a903b9043e0d4810e80c706a403141d78352075a0e8c1a903a1071e0d481c6838b06a40e241c38352070a0dec1a9037906de0d481b6835f06a40d7429b83522d2a0cfc1a9033d06360d4818c830b06a40c24179835205e20bbc1a902ed058e0d48162852b06a43ff41618352058201cc1a9007105460d48150829f06a40a741418352050209dc1a9027504e60d48138826b06a409a412d835204b2148c1a9054d048e0d4812284d706a429a41218352048212ec1a915c104460d4811084af06a45764243835221b205dc1a9017502b60d480ac80e306a4038422b835208aa11fc1a9106901b60d4806c846706a4638422999be09b209ec13d057505265a9890516d20bb40a4422597f2244c1568000835b31fc4858c6b16ca06aa0c9cc2f1212306c3ed85e50359037e3b48b5313be026c0218c7f04b6179406f81ad0baa120c0c98c84843301045f941c9879205c619485a30392000207fcc1b18b605c407f8c6d0082128a10bc3190806242a05ccb670c1e02e2104cb5313be0a5410440b998362d4c5e48193017107a634883e7093e1922058cb0d0ed2153c05880550c8a240c5c0855f087902c65a980b083c72c2449841b9961227520d4c229121d063e5b38b530416063a0cbc00d13a9063e5518ba5031e183a0c0c22b14bd05ce63f81730bca320c5f482bd1532143c5e4417396a608f4104415f920a001c29a88050449024e1488092823f2d9c4a6411d920a1a6c14d411398fe28dc4f940f198fe026c1c440e185c6164c01587ca81a3057c5aa80d081b71e0c3c9883480ff31fc48484a301e2320c0cb4013921e03844858907121201fc009823280ff08a44838055120615f4484869f00fe1bfc37d811319e22e4c5518bf30d22036c21c85730ab62e8c58e8b0d181e090c2af8133173e) (q (ReplayFast.packedGroup 6 0x14a205cc00d121a02c44858257121e07dc483804112061a7c05c825d054e0b8c2c287b70f6213f205cc90f0167010c00182e301420dfc32381d307b602343af81cd06bd02c600f804300a2243a020c90700060ecc4878043003e01043238bd51215025629582ac811f0484275408d8006194c1fb4009829e10d4004407996a601e4273823c80f3010c5a980e880ef328400fc01f120d019614a890c807f010c0018369018a01e2015cc6d176206fc0e4402192121f6c4858c6b0b1e028a00ac2e9044e00ac166401183060d0a004c7af077100160218011002a07fc54f400380ca31b4483801f000a2d9c03b8a8f0f2e02544878ca117261b640108909185e004c5518b5303d22e7c22484450012306c3b287db1722050c0018c7f01362b9c22b8cf1121a028c66f87090b4600040da80a503dd00a621381948007241c482890f000a00846178b9316ce09ac0098b53154607a45cf800918362e4448487db00ee2a3c3cb80950892111436c806518da1d940a18007100a000c37186e10ba6023c4818b1f0119000e0218907120a243c0028021016202b405d890900060024014803f03f620446788c2f17262d9c0098b53003e2a8c0f48b9f18362e443ed8077151e1e5c04a8449088a1b640328c6d0eca050c650861912062c7c14685e51762085c5738457044a0f240c784a2811f241408d89d4811b010c6788c1b00262a8c6178907003e32845c98b67051a104c2f28309042e2b9c22b822501720f22040ca3104d900fe0218005120e241448780211212007c11a82d5000e164c1668647007e08b40cb8285050e03bc55e8902807f2d9c48780050042004c5a98aa3007e277c5c981e9173e002403b8a8f0f2e025422486d900ca31b463f804312121f6c0098b53120e007c6508b9319e2028c586825a8013010c5b38077151e1e5c04a8b93120a241c135890f000a00840098b530d36007c11a8aa303d22e7c2248c2f12121b640328c6d1942001c0f681eb1436073c5038009128e240c58e815905be27540c78b2519e20a42032c043120e02c405680bb003e001416a8b6700ee2a3c3cb8095120a243c34d826b1726001c0468c7f0db208d40108909185e004c5518b5303d22e7c2248445010207b40f58a1b039e0b345038009128e0ba44818b1d02b20b7c21c818f164a260c111809101f212340324081808624340478b6700ee2a3c3cb809517262414483890f000a0234010801316a61a6c00f823505aa2a8c0f48b9f08921114617890918fe02c405680bb0006328460d815712ce00a45c88cf119be043c15a843b16120d9c24686090a820d140e581fb11fa0b3400082e9036a227c384843915ce240c58f8080811f241c482826b000e056c0a9814700c22432046c907003e0014482890f0d36124c0108909102202344838905028a052c047890c811b02cc04686e3085e2c3c0ec81010e8902ce408825d120a124c1358007100a1a6c5848a3f001227d2058c043000a241c482890f003e05dc26580b103ee1582058c905000e241c135800502ee131426080dd016202cc16e890c81bb1f1c14a890c8167010c002823500f60b541328043120e24140bb84cb000a02cc00f82d500ee31b46178b67151e1e5c04a8b931836106448487db11ce2d4c65082c9154607a45cf8cdf161a1d9408f825b0576179421d80e0816302c40218905120e001403d81770982131426582d504d6001c591890d05ba0b6414a824f0f8e084c13040b180862e4c03b8a8f0f2e24140598b5307ce241c487800501ba31845cf889502ee007c26084c5194209ac0038b67037a0aa458f858101621a344868cdf05ba0afc6368c7f0db200840d58155031e10ec078c09b03b60c32070cbb1042e2b9c0b882790685000e002890f17262d9c5bf802100262d4c06e89df170233c40028905120e09ac08e86d918fe2d9c03b8a8f0f2e02545c9890f0042004c5a9801f154607a45cf8449088a000c63681ab1942337c21d890d185e2dfc0aa89f315ce05c438483430b46030c0008ba5036a0294586878481bb2c343b44003920e2414487800504d600844848967000e000c4868061021d0196678837d003e3284135800715ce243422b8061028e10d43cd81cb11fa00040da870919bd0016483890504d6001c485890d000a240c0d7805500ca03c40218907120a001c135890b121a001448181af00aa05dc056801f121e15f434d82e104ae056421c810d03ee075c07082430ff6037416b8303141a16fc39b8164821b010c5b38907000a158c0098b5313be01dc5478797012a2e4c58e825518c22e7c2248445120a33c448184390d3609ac486857d05c2157c00f8ca102ee058c05689d50362176463f822119bd03c6001841b00c101960218907003e2414487890903ee019460d82d701c10196021890b000a2c7412a89070ac62e4c48289030afa001c135890d035e01541298b5300ca31ac6188c61173e2d9c00f890f121207dc0eb825704860c0c058811901a2092c678855f1942082410b8ae708ae0b4c0b9822d145a074c13f8b2880ab13142608060800b242c4868257120e2414487869b04d6001c020890900aa06bc002848703ce1034152896702f20efa002c905120e243c485890d016a01044848055035e09ac0038177017602b436f8005091a106c0304005920a1a6c13580070c5e) (ReplayFast.packedGroup 6 0x9bc01081cb005101ae01c80410062241c0168013001e01dc028801515462c3407e8c6b0eca24341d8896719e21f6c5b482c118361e5c1f385f311c2239c34f843904ae019463f810f02f21ccc66f814904de0cbc0514065805a0a6402c4061805a241c4b3869f08722434088813500c220440734061808200c40098039005a241c0078077121a014442c8071025a044409a8b0912ce0a544a88049002a2da45518b0d0762277c07e8cf10fb60b0460d879707ce17cc47088e71726337c1824059805a241c4088967021e039a028c015172601440338b9e80a3007c021802d120e07b4038805118d6016400684390d3e08dc03082350f960ba4412897d0dbe00fe00f80130006010c483823500f60b5c1ed81eb15a2315434b830b007d018600f80030086016432381ed00a231ac0e7806107020d6c320839480c300b4483801f0086000c0f680590c8e00342be8811087201446358061070608d40f587cb18aa0a1445b4061920e003c01680f30dc2159202cc0430302241a02bc19903360d3a028c051007201040218013120e00c4007802d00ee191c00680bb121a02b45c9801516d20b041e18445161a1e040fc81190afa058c2ec809f01a233c402b81ed070225041ad821102160e5202bcb1d052629541068ae708ae23f400080c880a3010c0c08906802b241c2be80510086007c0018907005a10e402c80570d3202b405d82d7030207b400680150122094449a862907f220542c687d505e90146486890700ee010c016803118362a8c02c805700a2001c03881af12ce01540bc80610c121e440d481de80b3000c021801f005a241c02b806f000e01c432080ed07020f6c1ca80a9121a043c15a896704ae216436b80610486182418186ed067a07ec17b826280af015c483801f0086000c016806f000e01c432080ed07020f6c1ca80a912ce243408782b504ae02d442c86d700b201840b0824312a2005418181fb0b5a0cf44f58b2c80b300b448384390d32001c05a81af09fa12340304057921a000c483802d003e010c34c8a2900a231fc0038071035e10e402a8057030202440ee8629091a298409f4057805a241c00f8013008600e4007807706ea2a8c5f9864919e2001c03880550016324460d87db12ce23840bc806102c2054c4a88609113e2a2c00a81fb068a2c3406c8c6b0126028a028c90d120e00b41678257000e069c08881b8809708f45cf80a280933404533882906b10106176800280732d4c009c00f002500c60078c2e805b2424007c01f008600c448781f7005a2434020890305c60144517890b049e241c038804b001e028401284090ff6071c087803900fa01241bf81d30982016414080bc8097007c021890f145e093403a40318086000c020802d0096003448189070d3e15f40ee808f03e6243c0fb805700860104016804b120600e4483869f046e24f448781f700f62b1401882e308f5015e48582e306fe191c0e983db017e29844f1813e8097007c021804b17aa242a025c0411206241c34f8039011e043c024c04305c6243412b890f03ee00b41bf81d3017e016402b80b710b20ad44b38a61052a038a016c0b100d6020c046802d114e01245a983750162242c635890f1726022412780b30c922e7c04e81131816019400f8b9300822c741ba8649173e0b8c4868257121e07dc4838903000e09ac025829b047e306c05d86d717ee2e3410d824b047901960fc8064813b000c48780b112160f6c0e9837f121a095c00e80e50ebe0cdc1818b470dae269a044c01f121e0b8c02481f70585020e041808d005a2d4c058808900822c741ba8b9312062c34125855f0ac6024c0998895173e1a340208903120e10e42be869f12f231fc635890b121a06b40d5816702da0e5c3e9873110ca2cdc157408980ee2b9c66f843b043e33c438440838006007c021808d05c6012448781f7121a2fac04181d307b609f404482ab049e05842c9408d8086007c02480b11216243c0fb890d04ba02343d581610b250236058890b121a241c487802d1022097402089030872012412b82a7034e0c0c0888043003e2c24171837f0082240c34f890d01ce13f41b787ad011a02e203ac37f15ea0232032c041163a240c14981b2805b012402080b11216241c481890d005a33fc6808beb179a0d4c1a8842d00ca007c0218003121e24340168beb19fe34041a9804903ee0b8c04181d307b6073413e824f055605841634065803e010c12e890d04ae0b8c03282710f8602e2032c0030086020c0c580750082240c34f809d018a273c26284c100ca0a9c3d887b709fd02e60b082c8805b01dc0208b1d16a6002c5c983750162242c6358049005a17cc5cf844916ee30c44878cdf120633c405981f90232034421d88fd000206d43848ae7042e0a4c06140b3920e2a8c10c402d920e09ac003890d04ae243c0fb850b038a000c1ed82e3121e0dfc0fb82a7047e0c0c06a8a4f005a1bb2025c04304d6001c486825705ae060415b823e8093000c02180b11216243c48680b9016609741bf81350606010448189070d3e08dc006893d0142095c0fb82e307b6161404686530ebe293c1af89cf131603bc0fa84d901f60da4062838500ea020c4bb879f0c76245419282a301c2204414f850b040e012402581ba81c3240c34f800d139e2f1c27e81dd15be123c18783ff0626))) (q (q (ReplayFast.packedGroup 6 0x1dc48780110002240c04f803f19be2e4c551869107ce2c7c4e3805b18da19245cf803503f2046415d843b16d20e544c5802b8ece082c60d8ba50fb61794251802a806b00e400980430006241c03b800f0142243c00880011206027c01f8cdf1216083c36986af072a262c5c98aa30d220f9c58f89c70c922e7c02d8071001a0504636864707021d9c40d8b0d0eca1a0c0b18c0f05762a3c21d804f120e00b400980030086243c4b3890307020df4006890b102224c45e28b0f008a053c02380970caa00d40d0816b0dd204140958475127e033423e839107c614a2027c09b15ce05c41a181830093004c03c846d03dd00fe001890f0022000432089028023241c00780430072000c551869107ce099c5c9890f18da242c5f7826b121a17cc5cf805f0092262c01f8c7f0db206ac00881f90c822fca008c03100ee003c66f843b121e31b4485811901362b9c0b881eb002101260018013120e010c01c8031001e01dc485807b041e1a5c551869107ce099c5f7826b0be62e4c5cf805f19be243416a890f18da00fc63f86d9035610ec01b801d0322240c58f89f903a2271c54781f90826046410180f0806f00e403b800f19be31b434883e704ce17cc02f890b0db231fc0d5843b0eca026c5738171068600dc0c1403f920e2fbc483802d00da0484022403780722c341d88b9303f100a6483802d0d3e023c022401d98fe00a44868cdf19e200fc00e8049006e000c00f804300de0e043208395015100de58e803680932a8c24f401d801e010448380390d3e0004047803f16d20b045c98067173e017c0148c6b121600745d981f8803b000c0188077005a241c4868019003a039434f843919e2095c66f83db18fe0464068843b0dae043c15a8967060e0a541b381670b9a269c0d18aaf067625aa01bc0390082004c018800f005a01dc4858c6b16d20b045c98067173e017c0fc811901a210ec1258293006e29540ed820d142e320c5738aab00e500fe483857d121a00a4485800104d606bc09288d8807b241c003826b05b100de01c802d0062004c03b8c6b12162da40fc811901a21f6c21d825f048100a64868043005a241c009800303d6259c014857d0d3e074403d806f000200dc027802d120e007c021800301ca062411a808f12ce0a541ed81ed033a083c15482cb026e05f413b8283031a2dbc1a9833913020cda01bc907003e010c2be869f006e083c52f40378006010c01c8077006200b4483800105ae1a7c0478967052a2a8c34883e704ce07ac014806717262e7c22487db19e20f6c2be81d1151e157c21c86d900f601bc223837d026203ac1808a6106ce2c345d983eb006e07e401e800d03ba00fc00d868713f2032c21f88710a0e248c174808705221aa463682b512b100fe0018043120e0f6c11a84df06d2063407b854b067500f60218003005a241c0f582d7046a259c014807b00de15f434f81d1088e04c407583eb0002023c1be8a61060221641ed8439133e28543dc841106f20da459a87490a3e2b42014c0030026010c4838001046a1a7c047857d03a201ec037800704d601745f88085037a037422384110b760df448681310d2e022c02a803c802b00e434883e7076219245c98b9e8003241c0218039006201dc0078aa30d220f9c0008c6d121600845f9864919e200a463f86d9002a00340c08b931836016c5cf82df0bca0bea00ac043003e00b44838001121600a411a869f087200540388281009207b43e5814105d225f401f8824809300e4018802d120e003c03b8001121600a466f890d0db231fc6788aa30d220f9c0108bf30c92099c00a8c6d015a02ec60d87db11c2239c0d5843b1726058c5cf85d9049100a6483802d08721a7c000881112ce00b4483801f0086242c03d82d5046a243414c80e706fa04440f081b7022a24e2010c043003e0004485802103da073c1c080290c82000a014c39501510086483802d0072003c01880770fb62a8c34883e704ce2e4c60d841911ce005434f81d1151e0004636890b161a2ecc3248b9f0eca2e4415d8021120e00e4009802d0006010c00a869f03a22a3c5d98b9315460004485807b05aa07e40f780ed070200a40cb823507b60124021801f000608d4063806f05aa00142c989250da6035a024c0f513f100a603b8cf101362b9c4868cdf08ae029413640218306179410b802119e20bba010c077120e010401c800f005a2b9c22b896715461a7c21c881119e2243411282990792039c2518239035e05445d28b690b6e1e1406786e10ba500562be89068003241c2be8041005a241c03b800f0062004c01c8cf1154601443ed801516d20b0460d890d0f2e0f9c2f988e111ce1a7c21c8071161a103c4b3885901fa2a3c5c8802119be043c15a8029026a0a54584805912a2055c024843b11fa00040da870915ce2e4c06f4029805a241c0108b0d19e21a7c21c8051121a00540328039002600c403b800f005a01044838aa301fa1f6c5b482c118361e5c1f385f311c2239c0ab8c7f1722103c54783b10dae095c03880ad0176337c15a89a70876090c19683330f0a05242f2819315ce089403f8b931749008601c80410062241c009800f00ee00b4486805115462c341d8801501fa216467887db16d20b0460d879707ce17cc47088e70dae095c05680bb18d61d94030806b102231fc66f89d10292) (ReplayFast.packedGroup 6 0xde01c81f8801f003c03b807e806b001448382b5005900ce00781568013241c0048068801700e4005403180621792017c077153100ae01c8374805300c45c8402780721922012c0411749008e03b843a804301dc573401f942e243200ec03111cd006e3ed802c803309ac4834017800a1b5c4864015904e2432009c02d120e0014486800312061a7c21c829900b100464868005120e000c4818001003a1a7c047809500da00a2001c0030086007c008830105fe191c1c0830300de297c1ca89251732164c2058907000a00b4021890d00121fec36b82b5020605840e185668023004c0f6838106ca0d6c1088109020e0042009c005121a010c00180150026216436b806f0086000c0168009121a0e044b18641072a1bb40fd85ad0952259455d401581da000a009c013120e008434f8907121a00140168003021e0ad44b3808f052a00bc1b34013808600c401c8077001e00b44838005121a306c5c9879707ce13743248b9f17222c7c00d801913f20a5c00b840f151e043c3ed82670832239c66f8b0d0a9e08f42f280d3027a10ec009890712ce00b2009c179154612dc07f821715ce05c403f804519e20bac04040118086000c0378868801b24340028007007a048c16e4009921a095c002c90d0022240c01c801f0086000c487806f001a242c002839500122a8c34883e70be62e4c5cf8b4305aa164c4928235018e1b4c279803700260a1c1448a91029a05fa008c039003e010c001890f00de003448582d50b2624941be8b4300122a8c34883e70be62e4c5cf8001005200da004cb930086007c004828f052e2cc4597800d121601ec16a855f120604bc094823509e60b9416884df0cee0992004c015002200240094015920e00b4021826b001a242c03d82d5121e2434586802300021a6402e857d035e00f400a8085134200740d28a8f024e2c2455188590d9210fc59a846d0131008e5868b1f1546303a00ac907007a1a64135813b056216241f781af1611004e00f8043001a242c03d82d5046a13b42794009802200b4483890b121a09ac00380090006007c021890b121e00342798287050a08d4037800113de240c0e0892480130ac43e3803d052a044426280088023010c483802d0072003c03b800d121e31b44858c7f0db22a8c34883e704ce33c400881811836271c3ed84190c92012a008c90712160044486869b04d6001c3e38111026a2c2447d40118086242c11a807b05aa099401180390062003c03b8cdf12162a8c34883e70db231fc0088c6d161a00541d8805b047a06ac08c81db0876026c1a18ae70652087a008c013001e00e4018807712160044551869107ce1b6463f8c6d00462c3400a83b100b608f467881ab0232026c5738cdf00ee10ec384821e8047007c01689070086340467f890b001a13cc13a827305420a7411a82d105ca01ec16a8353121a28c432f805700a5004e00f8039006201dc0078043120e00b4485800d00222a8c34883e709e60ba411a82d105ca1b6463f807b05aa31b4132890d19be0f046788b0d002a0ec402d823d0356046421d809b15ce1c24112821f068633fc6808a17069e060c585884d06a603040cc823108210046486802d102200e45868cf115460ec411e802300262c340198043007200b455180af01562a3c55984b70532004458f40138026010c00f890f001a242c0f6802b06fa2a7a011c0310072010c007802d00ee000c4838b0d07d20f9c55183b100b631b4487801502320aec249869b001a242c03d82d5187a10ac01a803b004a009c01181830532216410b801115ce13ec22b816f02d629c42d48cdf14821c245e6821e8067241c0078043005a243c10084930d36003448582d5053221640088903021200cc02381e30b8617442c080630a8e02dc28c8c3507be146a01ac043003e0034487890b002607b4015837d153d00ae4838493121e00ac00f890f03da003448583fb000a251c239402b9206000438c82be802700c401c800f00ee00b44838b0d07d20f9c55183b100b631b400a811905761a6c0c1829912ce085c57384570056241c00f8013008600b414c8011163e216434d8aa3161a0034485807b05aa0df42c080630222151c23481d105922a3c5d085d3063a09e40db402b96120afc5e280bb015a072c1144011805a241c0d781b8801b0044006857d120d00364818043000600b4483890f00221bdc1c086471036216c01585810b06053c48680ed001a028404f890b00f60b5411a83db12c619045d586d312a60a2c13d8533045e099449c81b7029a1364419817f109e212c422884d02ee2f1414d80bb074d00ae48380390086000c4878647154600444e38b9312160f6c2be8903163e03b41c08b0d181e00ac11e8049165e0a5c54780a7145500ae483803100ee003c021801f007200442be8aa318da2e4c34883e7138e016c48586d918fe06ac4818cdf0876243c1c08649173e1bdc08c809b15ce05c41a180a903050046483800300221a7c015890f0c82240a015c043120e000c008869f12062434050890f13161b4c0158a8f0f4214cc3418b3a805700444838043007201040168031001e01dc487809f0d3e240c1ca898b17262a8c34883e7163e271c02d8c6d0d3617cc5cf81f902320aec66f843b16d200aa008c90d120e00340a080110d062a3a008c043007201040168031001e)) (q (ReplayFast.packedGroup 2 0xea002c03119e2337c00980110006002c0158aa317e6009c60d88e1003600745cf8033004600a463f8903002e0004602804d004205c4136800f19fe340400f802506a6001c5558004800f00bc6418bb118d600e45b4800700320024006801501b6001200ac0150842181c0164039807213c201dc03d1219) (ReplayFast.packedGroup 0 0x243c5c98011183600140018aa317e6240c0008037006a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x44000002000000020008000000004000090088000000420100040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x44000002000000020008000000004000090088000000420100040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x44000002000000020008000000004000090088000000420100040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 44, 53, 58, 87, 91, 100, 103, 122, 159, 173, 205, 230, 234] 0x44000002000000020008000000004000090088000000420100040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j7.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j12.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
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
