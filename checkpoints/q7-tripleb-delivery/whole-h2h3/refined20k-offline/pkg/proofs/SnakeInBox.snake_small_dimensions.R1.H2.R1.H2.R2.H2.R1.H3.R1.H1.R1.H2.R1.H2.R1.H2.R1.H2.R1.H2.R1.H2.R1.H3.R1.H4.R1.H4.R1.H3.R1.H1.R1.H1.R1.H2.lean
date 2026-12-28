import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1696cb29a)) (leaf 0x17a2d452895)) (.fork (leaf 0x1ca1d432825) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1b235c64859)) (.fork (leaf 0x16e27c4b893) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x105177) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1161a5) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1822fc5d8af)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1d239452865)) (.fork (leaf 0x17e2844f88f) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1a233464851)) (.fork (leaf 0x15a2744680d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1622bc4782f) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1816fb2a8)) (leaf 0x1f22e45b899)) (.fork (leaf 0xe21a432829) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1422744d81d) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1be3446788f)) (.fork (leaf 0x20220438861) (leaf 0x12589a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1d62b4558a3) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1422744c821) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x16224446889) (leaf 0x12c828))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x2402803004003004)) (.fork (leaf 0x1822c456831) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 52 7 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 59 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x173ee02a0)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1ce1bc33863) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1b22844c889) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x19a32c6288d)) (.fork (leaf 0x1f61ec3985b) (leaf 0x123816))) (.fork (.fork (leaf 0x10314b) (leaf 0x1de39c5786f)) (.fork (leaf 0x15229c52889) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x2023045f8b9)) (.fork (leaf 0x10616f) (leaf 0x11a804))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1de39c53867)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e635c69893)) (.fork (leaf 0x19e2bc4780f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x20238460881)) (.fork (leaf 0x1822c4578ad) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x2b7)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0x1d61ac3182b) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ce394718a3)) (.fork (leaf 0x17a2744a88d) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1922a444809) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1da2c4568a5) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ce35c648c7)) (.fork (leaf 0xfa1d432835) (leaf 0xc4581300))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f63bc758cb)) (.fork (leaf 0x16a2a4528a3) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x16a2744a893) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe619431823) (leaf 0xde13c1780f)) (.fork (leaf 0x1762dc59893) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 55 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(start h 3 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x14f8ee)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xee1bc34867) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f23646a899)) (.fork (leaf 0x13225c4a889) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1d636c668cb)) (.fork (leaf 0x1021e434839) (leaf 0x122814))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1d239c718a7)) (.fork (leaf 0x13e25c4781f) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x19e2bc4888f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x188f0a2ac)) (leaf 0x1722d44c839)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1151df)) (.fork (leaf 0x17a2744d81d) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1de33c6584f)) (.fork (leaf 0x18628c41803) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1141f5)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ca354648c5)) (.fork (leaf 0xfa1d439855) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x14e29451883) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be3646b897)) (.fork (leaf 0x1a625449883) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x12222408809)) (.fork (leaf 0x1101b1) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 61 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17a6ed2a4)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1ce19c23827) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba3546689d)) (.fork (leaf 0x1762744d88b) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1021fc3b83f) (leaf 0x124818))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1f63d479873)) (.fork (leaf 0x1d22c454889) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x18e31461883)) (.fork (leaf 0xea1cc31853) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1c22844f89d) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1aa34c62855)) (.fork (leaf 0x11318f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x5b036)) (.fork (leaf 0x1822c457831) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe21b43282d) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e639c718a3)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1a233c66891)) (.fork (leaf 0x19a2444688b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xba15429815) (leaf 0x2023e4748d9)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b232463889)) (.fork (leaf 0xfe1dc39837) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1aa2744a815) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd219431845) (leaf 0xba16c0e81b)) (.fork (leaf 0x16a2cc4a835) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 57 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x16bed029c)) (leaf 0x1ea2d452835)) (.fork (leaf 0x390360680ca18822024) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1ae27c4b817) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x19e3346588b)) (.fork (leaf 0x1021e43b869) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea39452865)) (.fork (leaf 0x13e26c4b88f) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e234466851)) (.fork (leaf 0x15e2444788b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1857032aa)) (leaf 0x1822e45a899)) (.fork (leaf 0x1d21a432849) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1be35c4f85f)) (.fork (leaf 0x13a26c4a81d) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1a233c4784f)) (.fork (leaf 0x14622c41803) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ea3545a875)) (.fork (leaf 0x1d62b45588b) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca334628c3)) (.fork (leaf 0xf21d439865) (leaf 0x11d88a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1f23a473869)) (.fork (leaf 0x1822844e821) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1a22c448889) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x11620c05803)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 53 5 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 60 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1776e72a2)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1ce1bc33847) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1c23746a8cd)) (.fork (leaf 0x17627c4e89b) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ba3446688d)) (.fork (leaf 0x1021f43685d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023c4748d1)) (.fork (leaf 0x1622a452889) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x2023045e8b1)) (.fork (leaf 0x1021c43786d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1111d3)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x87)) (.fork (leaf 0x1822c4578a9) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x2bf)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xe21b43582d) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1d639c718c3)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x19623c45883) (leaf 0x12781e))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ea1d432835) (leaf 0xc658523e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x16a2744c895) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xea1541a815)) (.fork (leaf 0x1e62dc59893) (leaf 0x1646c1298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 56 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(start h 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x150870)) (leaf 0x16e2cc53837)) (.fork (leaf 0xee1a433827) (leaf 0x20230440841))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1422644a889) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1d633c6588b)) (.fork (leaf 0xfa1ec3585b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ce2dc53827) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1be27c4781f) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b635c698c3)) (.fork (leaf 0x19e2bc4788b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x2023e470881)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x18c7112ae)) (leaf 0x1f62f45d8b3)) (.fork (leaf 0x1d61ec3786b) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x17a2844e88d) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be33c4784f)) (.fork (leaf 0x15224444809) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x10f1c5)) (.fork (leaf 0x1ea1d439865) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f63b4758e3)) (.fork (leaf 0x16629c51883) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1be35c69897)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd619431843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762d4598a3) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(pinD h 55 0 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 62 7 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x17def42a6)) (leaf 0x1822e45b899)) (.fork (leaf 0xd219c32849) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x17627c4d88b) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1762bc568ab) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1a631c61883)) (.fork (leaf 0xe618c29833) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1d239c728c9)) (.fork (leaf 0x1822844f891) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1b235462895)) (.fork (leaf 0x14224447889) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x6a054)) (.fork (leaf 0x1822c4568a9) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xe21bc3384f) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x14227c4d897) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1c234467851)) (.fork (leaf 0x15a2744888d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1de2c4578ab) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d232462889)) (.fork (leaf 0x1ee1dc33837) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1da3ac728cd)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1ae2644b893) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x1422741081d)) (.fork (leaf 0x17a2e45a835) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(inc h 58 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x14e86c)) (leaf 0x17a2d44a835)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f23646b859)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b633c668cb)) (.fork (leaf 0x108177) (leaf 0x121892))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea394628a5)) (.fork (leaf 0x14227c4781f) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c234466851)) (.fork (leaf 0x19a2b44680d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1de2bc5588f) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x15587a)) (leaf 0x1f22e45b839)) (.fork (leaf 0xf21a432849) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1be35c6785f)) (.fork (leaf 0x17a2744d895) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1de3446788f)) (.fork (leaf 0x20220430841) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1d62ec568ab) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1aa324628c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1c22844e891) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x16228448889) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622b448831) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 53 0 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x176ee62a2)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xee1bc33827) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1a23346288d)) (.fork (leaf 0x102a03) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x114a27)) (.fork (leaf 0x1722a453889) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x2023045f8a1)) (.fork (leaf 0x108a0f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1ce31c53867)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3a43c86d0d41a630849052)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x85)) (.fork (leaf 0x1e22c4578ad) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x2bb)) (leaf 0x1f62ec5989b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1d6394718a3)) (.fork (leaf 0x1ba2744a81d) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x13623445883) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1da2f4588ad) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ce33c638c3)) (.fork (leaf 0xea1942a835) (leaf 0x11f80e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1de3ac5586b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1aa2d44a893) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xba1540e815)) (.fork (leaf 0x1762dc59833) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 56 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 105 [106, 109, 97, 121, 73, 41] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(start h 5 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x16fed829e)) (leaf 0x1722dc53837)) (.fork (leaf 0x1ce1bc34867) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1be3746d85b)) (.fork (leaf 0x1722644b889) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1d63346584b)) (.fork (leaf 0xfa1ec3986b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1de1bc2782f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1d239c638a7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ae35469853)) (.fork (leaf 0x19e27c4788b) (leaf 0x129822))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x2023fc70881)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1578fe)) (leaf 0x1101b9)) (.fork (leaf 0x1d61b43582b) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x2023846f8d1)) (.fork (leaf 0x17a2844e895) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1be33c6384f)) (.fork (leaf 0x110a1f) (leaf 0x12681c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1d62bc5588b) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1aa33462845)) (.fork (leaf 0xea1cc32855) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1c629451883) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1be35c698c7)) (.fork (leaf 0x16625c49883) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xce19431823) (leaf 0x15222414809)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14b866)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 54 6 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 62 1 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(conC h 7 (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x153876)) (leaf 0x1722dc5a839)) (.fork (leaf 0xe21a433865) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1fa3746689d)) (.fork (leaf 0x1762744d81b) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021fc3783f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1c631461883)) (.fork (leaf 0xee1cc29833) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1822844f899) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x11718f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x6604c)) (.fork (leaf 0x1622bc48831) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17a2ec5689d)) (.fork (leaf 0xe21bc3584f) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ca38c62865)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c2344678c9)) (.fork (leaf 0x19a2744688b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1a232462889)) (.fork (leaf 0x1ee1dc39867) (leaf 0x120810))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1b235c6a899)) (.fork (leaf 0x10e195) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1ca1a432863) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17a2e45a895) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 114] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x16ced229c)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f23646a8c9)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b6334658c3)) (.fork (leaf 0x1021e43b839) (leaf 0xced96242))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x17e2ec5789f)) (.fork (leaf 0xde19c2782f) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1de3a4738e3)) (.fork (leaf 0x13e26c4781f) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x15e27c4888f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x110a1f)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1568fc)) (leaf 0x1722d454839)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0x13a26c4681d) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x19e32c6384f)) (.fork (leaf 0x14624c41803) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xc214427849) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1d62bc558a3) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1aa334648c5)) (.fork (leaf 0xf21d439835) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x10613f) (leaf 0x1d239c54869)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b235c698c7)) (.fork (leaf 0x12e25449883) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x14620c11803)) (.fork (leaf 0x360300588ae1582a048030) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 53 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 88 [87, 86, 84, 96, 72, 24] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x152874)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1ce1dc33847) (leaf 0x20238440861))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1c23746689d)) (.fork (leaf 0x13e2744d81b) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1da3346288d)) (.fork (leaf 0x1021fc3b86f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x2023c4688b1)) (.fork (leaf 0x1d22a452889) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x202304588a1)) (.fork (leaf 0x1021c437851) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x14227c4e891) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x1ba35469855)) (.fork (leaf 0x11018f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x5602c)) (.fork (leaf 0x1622bc54831) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1822f45d8ad)) (.fork (leaf 0xda1ac3282d) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1d639c71863)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c2344678cd)) (.fork (leaf 0x13a2444688b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x112a23)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x19231c62889)) (.fork (leaf 0xf21dc39837) (leaf 0xc758723e))) (.fork (.fork (leaf 0x103145) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1aa2d44c895) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x172ede2a0)) (leaf 0x16e29c4b837)) (.fork (leaf 0x1ce1a433847) (leaf 0xde19c27847))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f636c6985b)) (.fork (leaf 0x1b22644a889) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1a23346588d)) (.fork (leaf 0xfe1ec3985b) (leaf 0xd259d338))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1de39c678af)) (.fork (leaf 0x1111a7) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1161bf)) (.fork (leaf 0x10116f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1de39c638a7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b635c69893)) (.fork (leaf 0x15e27c4780f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x2023c470881)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x2b3)) (leaf 0x1f62f45d89b)) (.fork (leaf 0x1d61bc3582b) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ba2f45089d) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x15226444809) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1d62ec5582b) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ae33c648c7)) (.fork (leaf 0xf21d432835) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1da3ac6586b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1be35c63897)) (.fork (leaf 0x16a2644a893) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(inc h 55 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(start h 1 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x154878)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1d21a433865) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1422744d895) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x2022043c871) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1d62bc568ab) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1c632c61883)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1d239c72869)) (.fork (leaf 0x1822844e899) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1aa3144a855)) (.fork (leaf 0x1a224447889) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x2102202402803004)) (.fork (leaf 0x1622b454831) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17a2b44e83d)) (.fork (leaf 0xde1ac3384f) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d2394628a5)) (.fork (leaf 0x1be2844f897) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1c2344668c9)) (.fork (leaf 0x19a2b44888d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1de2c4578a7) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1d234464889)) (.fork (leaf 0x101177) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x107147) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x10f1a5) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1c23646b859)) (.fork (leaf 0x1ae27c4c897) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x7a0d416825)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(bitC h 58 0 0 (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1696cb594)) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f23646b899)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x19e334658c3)) (.fork (leaf 0x106a0b) (leaf 0x121812))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1171a5) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1822fc5d89f)) (.fork (leaf 0xde1ac2782f) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ea3b472865)) (.fork (leaf 0x1be2844f88f) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c234466891)) (.fork (leaf 0x19a2744680d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15e2ac5388f) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x181efc2a8)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1d21c434865) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1be35c6789f)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1be3446784f)) (.fork (leaf 0x20220438841) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1762b45588b) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19a324628c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1e23a473869)) (.fork (leaf 0x1822844e891) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1a224446889) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x640a813024043084)) (.fork (leaf 0x1e22c456891) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 52 7 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 59 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1518f2)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1ce19c31827) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1b22e44c889) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da344668c5)) (.fork (leaf 0x1f61ec3585b) (leaf 0x123896))) (.fork (.fork (leaf 0x10c14b) (leaf 0x1de33c5786f)) (.fork (leaf 0x1622a453889) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x2023045f8b1)) (.fork (leaf 0x10716f) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ee39c53867)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e635c69853)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x12a824))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x5)) (.fork (leaf 0x1622bc56891) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2b9)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0x1d61ac2582b) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1d6394718c3)) (.fork (leaf 0x17a2744a81d) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x11e23445883) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17a2c45688d) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfa1d42a835) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1aa2744a893) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x7a0d40e815)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 56 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(start h 4 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x16f6d729e)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xde1a433827) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1b23544c859)) (.fork (leaf 0x1422644b889) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d63346588b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x122894))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d239c71867)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ae35469893)) (.fork (leaf 0x15e27c4788b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x2023fc778df)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x15787e)) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0x1d61b43584b) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x116a2b)) (.fork (leaf 0x1ba2744d81d) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x19e32c4784f)) (.fork (leaf 0x10ea1b) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1181f5)) (.fork (leaf 0x1762bc5582b) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ca354668c5)) (.fork (leaf 0xfa1d439835) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1101e9)) (.fork (leaf 0x16629451883) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b235c63897)) (.fork (leaf 0x13625c49883) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1322240c809)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 54 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(conC h 6 (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x17aeee2a4)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1ba3546685d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1021fc3785f) (leaf 0x124898))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1f63cc69873)) (.fork (leaf 0x1d22e454889) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1a631461883)) (.fork (leaf 0xee1cc31853) (leaf 0xb8569236))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x14227c4e821) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1aa34c4a855)) (.fork (leaf 0x11518f) (leaf 0x12b826))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x5d03a)) (.fork (leaf 0x1e22c457891) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xfa1b43282d) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1da39471865)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1a233c66851)) (.fork (leaf 0x15a2744688b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x2023e4748b9)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1d232463889)) (.fork (leaf 0xee1cc33837) (leaf 0xc8589310))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e23b4758e5)) (.fork (leaf 0x16a2b452825) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xd219431825) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 57 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x16c6d129c)) (leaf 0x1ea2d44a835)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c23646a899)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x19e3346584b)) (.fork (leaf 0x1021e43b859) (leaf 0xce595242))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1be27c4d88f) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1a233448851)) (.fork (leaf 0x19e2444788b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x10ea1b)) (.fork (leaf 0x15e29c4782f) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x15687c)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1d21a432829) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1ba2744d88d) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x19e32c6388f)) (.fork (leaf 0x18622c41803) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x1762bc558a3) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca354628c3)) (.fork (leaf 0xf21d439855) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1d239c64869)) (.fork (leaf 0x1c22844e821) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x340580a012223846010) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x12620c09803)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 53 6 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1776e75cc)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xee19c23827) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1c23746a89d)) (.fork (leaf 0x1b627c4e89b) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da3446688d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x2023c4748b1)) (.fork (leaf 0x1722a452889) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2023045c8b1)) (.fork (leaf 0x1021c437869) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x14227c4e899) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1ba35469895)) (.fork (leaf 0x10d18f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x4f01e)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x63e)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xfa1b435865) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1d639c718a3)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1a233c668c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12789e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ce35c63847)) (.fork (leaf 0xf21dc39867) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1d638c6586b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1aa2744c895) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e62ec59893) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 56 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(finish h)⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x1508f0)) (leaf 0x17e2dc53897)) (.fork (leaf 0x1ce1dc34867) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1722644a889) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1d633c6584b)) (.fork (leaf 0xfe1ec3986b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1de3ac6786f)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1141bf)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ce38c53867)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x2023e460881)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x18ff1862e)) (leaf 0x1f62f45d8ab)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1d639c728e3)) (.fork (leaf 0x1422744681d) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1de33c4784f)) (.fork (leaf 0x19224444809) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d62ec5588b) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1181c5)) (.fork (leaf 0xea1cc2a835) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f63b47586b)) (.fork (leaf 0x1c62cc51883) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1ae34c63897)) (.fork (leaf 0x13a2644a893) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd619431823) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762d459893) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(pinD h 55 1 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 63 7 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17e6f52a6)) (leaf 0x1822e45b839)) (.fork (leaf 0xd219c32829) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x2022043f871) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15e2b45588b) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1a632c61883)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xba56d236))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1d239c728a9)) (.fork (leaf 0x1c22844f891) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1b235462855)) (.fork (leaf 0x16224447889) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x79072)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17a2d45689d)) (.fork (leaf 0xe21bc2782f) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3a472865)) (.fork (leaf 0x14227c4b88f) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1e234467851)) (.fork (leaf 0x19a2744888d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1622bc5388f) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b234464889)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xca58d240))) (.fork (.fork (leaf 0x104147) (leaf 0x1da3ac728ad)) (.fork (leaf 0x10e1a5) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1c23646b899)) (.fork (leaf 0x16e27c4c897) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x14227c1081f)) (.fork (leaf 0x1722d452895) (leaf 0x1686c9590)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 58 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x14e8ec)) (leaf 0x1ea2f45a835)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1b235c4c859)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d633c668cb)) (.fork (leaf 0x10c177) (leaf 0xcd593242))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1da394668ad)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1de1bc3582f) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea39462865)) (.fork (leaf 0x1be2844f81f) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e234466891)) (.fork (leaf 0x13e2444788b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1458da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x184f022aa)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1d21e434865) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ba2744d895) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1de3446784f)) (.fork (leaf 0x12622c41803) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762b45582b) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1aa334628c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11d80a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x14227448821) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1a228448889) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x10615f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e22c456831) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 53 1 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 60 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x176ee65ca)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1ce1dc37867) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ba36c6689d)) (.fork (leaf 0x13e2744d88b) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1da374688cd)) (.fork (leaf 0x104a07) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x2023c4778b1)) (.fork (leaf 0x1d22a453889) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x2023045e8b9)) (.fork (leaf 0x10c16f) (leaf 0xb5563234))) (.fork (.fork (leaf 0x102139) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x10f1d3)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x7)) (.fork (leaf 0x1622bc56831) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x2bd)) (leaf 0x1f62ec5589b)) (.fork (leaf 0xe21b435865) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1e63ac738e3)) (.fork (leaf 0x17a2744681d) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x13623c45883) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1622b44682d) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ea1d432855) (leaf 0x11f88e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1aa25449815) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x13a2540e815)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 56 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(start h 6 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1706d929e)) (leaf 0x1722dc4b837)) (.fork (leaf 0xee1a433847) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f63746d85b)) (.fork (leaf 0x1b22644b889) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1d633c658c3)) (.fork (leaf 0xfa1ec3985b) (leaf 0xd159b244))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ee39c718a7)) (.fork (leaf 0x17e27c4781f) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e635469853)) (.fork (leaf 0x13e23c4580f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x2023fc60881)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x18bf102ae)) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x1d61bc35863) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x202384688a1)) (.fork (leaf 0x1ba2844e895) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1de37c6784f)) (.fork (leaf 0x13224444809) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xea1cc32835) (leaf 0x11e88c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1de3b47586b)) (.fork (leaf 0x15629c51883) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1a62cc49883) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x19222424809)) (.fork (leaf 0x16e2d459893) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 54 7 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 62 6 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1538f6)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xf21a433865) (leaf 0x1d239434865))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1ba3344e85d)) (.fork (leaf 0x17627c4d893) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1021fc2f83f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x19631c61883)) (.fork (leaf 0xf61cc31833) (leaf 0xb956b236))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1c22844f899) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1ba3646a895)) (.fork (leaf 0x12223c46889) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x6704e)) (.fork (leaf 0x1e22c457831) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xe21bc3582f) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1da3a472865)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c234467891)) (.fork (leaf 0x19a2b44688b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1622bc558a7) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b232462889)) (.fork (leaf 0x1ee1dc39837) (leaf 0x120890))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1b235c6a859)) (.fork (leaf 0x13e2644b893) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x14f86e)) (leaf 0x1722dc59837)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1b235464859)) (.fork (leaf 0x10d197) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1d6334658c3)) (.fork (leaf 0x1021e43a869) (leaf 0xcf597242))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1e23bc738af)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1d239c718c7)) (.fork (leaf 0x17e27c4b88f) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ae354698c3)) (.fork (leaf 0x19e27c4888f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1887092ac)) (leaf 0x1f22e45a899)) (.fork (leaf 0x102169) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1141df)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1de33c6588f)) (.fork (leaf 0x18624c41803) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xe214427849) (leaf 0x10e1f5)) (.fork (leaf 0x1762bc5588b) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca334648c5)) (.fork (leaf 0xfa1d439865) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23a4728a9)) (.fork (leaf 0x10e1a1) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x16625449883) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x18620c21803)) (.fork (leaf 0x10e1b1) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 61 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1528f4)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1ce1dc33827) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1762744d893) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1da3746688d)) (.fork (leaf 0x1021fc3b85f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1722c454889) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11b806))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1822844f89d) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x1aa34c62895)) (.fork (leaf 0x11218f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x5702e)) (.fork (leaf 0x1822c457891) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1822f45d89d)) (.fork (leaf 0xfa1b43582d) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1e639c718c3)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e2344678cd)) (.fork (leaf 0x15a2444688b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1a232463889)) (.fork (leaf 0xfe1dc39867) (leaf 0xc758730c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1aa2d44e895) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xea1a432863) (leaf 0x4207c0e81b)) (.fork (leaf 0x16a2cc52835) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x1736df2a0)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1ce1a433827) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f636c6585b)) (.fork (leaf 0x1722844c889) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ba334658c5)) (.fork (leaf 0xf61cc3585b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x1de39c6786f)) (.fork (leaf 0x1161a7) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x118a2f)) (.fork (leaf 0x10416f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1de39c63867)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e635c698c3)) (.fork (leaf 0x19e27c4780f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x2023c460881)) (.fork (leaf 0x1622bc568a9) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2b5)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ce394718c3)) (.fork (leaf 0x17a2844e81d) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x19226444809) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1622b45288d) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ce33c648c7)) (.fork (leaf 0xfa1d432855) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f63bc758e3)) (.fork (leaf 0x15a2a4528a3) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1aa2644a893) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe619431843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762dc598a3) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 5 (by decide)),(inc h 55 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(conC h 11 (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(start h 2 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1548f8)) (leaf 0x1722dc54839)) (.fork (leaf 0xe21a432849) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ba2844e89b) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1a233c6388f)) (.fork (leaf 0x2022043c841) (leaf 0x12581a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1762b4558a3) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1c634c61883)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1c22844e899) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x14224446889) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x610a212422843084)) (.fork (leaf 0x1822c456891) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xde1ac3382f) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d239462865)) (.fork (leaf 0x14227c4b81f) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1e2344668c9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x128820))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1de2c45788f) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1d236464889)) (.fork (leaf 0x104177) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x10c147) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1131a5) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xda19416825)) (.fork (leaf 0x1722d452835) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7e217bcbb91382074c4e242dd86c20d740fb42db86ce0d940fb42d9a0b641aa139c2731d710b561398eb685a709cc75a42d184e63aca129c2531b990b161298dca8587094c6e442c184a6371a15fc2531b89097612e8dbe857709746de42b984ba36ea15ac25d1b710aae12e8db684bf097c6d042a984be367a153c25f1b390a9612f8d9a852f097c6cc429580163642149c2691a750a461348d38851f09a469b428d84d234d2145c25b1a3109861308d0885130984683426384c633ea136c26319f1095e675826d04ae3372143c26d19b10a165d485a885072e9c17c40b9974e02e205bcba7016d0a065ad827f91d22a9a13ecbaf0f36312c3cc427b8e161e6213cc79f0dd61dc2030c06100b6017c34e8895175d09de4678ab9120104860908baa84eb3b2c4758ecc84e73ab40008eae84e320b441788311066085c4c18987178d09ae0fd8bae82fb2e9c12c817c84cb344468980a38be2028c5dc425f9b2a08946cb425d9b6636d412cc719176109566d18c011b49094e6e082291b85094631a8bb2822736046bf8bf91aa904366b4810d1ad5002e0058d7b1ad235ac127800b04ce09a46bd81131a5634ec6a6800b04d2096c6bd81131afa35846b18d551a9234e41388d28849f34fc5fb8d40822735ac6b48d2117da348a005c273022609a469e82671a5e099468f82611a1e094c128825504b20974127800b20d2419c64f400b801632b2127c24f1975097612e8cc484b30964669425584aa338a128c25119e5094e12f8d00822709a4133825b04c2098c6a88d531a7e350469d8d2b1a5a34846918d1b1a1233ec089825704a6336c66e8cd7199603ec664411399d63394673811304d509ce134826704b635946b38d5504de353469d8d2d04e334646888be71a2509be6aa8d3f17e63502136c26d198e0874664426d84a6332a135c689175509a669882271a65099e12d82651a39096e133826904b6095c1298ced19de339c66d8cdd19ae332c07b8cc884d3098c67e426784c2342a132c26504c6097c67f426584c23432131ccf5000633da130cd030446341212fc25104b633c2128c25504a2338212ac25904aa334212cc25d04b2330a12ec25d04be419c8328c9c84bf002c655425d849e32e212dc25104ae337a128c25504a2333a12ac25904aa330212cc25904b641948318c9a84b7002c6544259849e32da12bc25104a63332128c25504a232fa12ac25504ae418c8308c9884af002c6534255849e32d2129c251197a094c12a905f20ba325212ac00b1945094e1278cb084a30944129906120be325a129c00b19490946659824f974e32ba005cba3194100260048c3f001509360048c3d001508ce0048c3b001508c60048c39001508be0048c2d0015001e0048c19001500160028bd7000d08a60028bd5000d089e0028bd3000d000e0028bd1000d00060008bcf000508960008bcd0005088e0008bcb000508760008bc90005085e5d48ba51785084e5d38ba3178107e65d28ba9177d07de5d18ba7177907d60058b97001107ce5c9800a83e32e4400541ef971e002a0f6cb73001507ae5b8800a83d32cb400541e79656002a0f2cb290015078e52b800a83c323fc00341df91fa001a0eec8fb000d076e47c800683a723dc00341c991ea001a0e3c8f3000d07164788006838323bc00341bf91da001a0dcc8bb000506de45c8002836b22dc00141ab916a000a0cac8b30005064e4588002832322b4005418f9156002a0c6c8a30015062e399800683131cc400341878e5e001a0c2c72d000d060e395800682ff1ca4003417b8e4e001a0bcc725000d05de391800682eb1c8400341718dae000a0b6c6d5000505ae369800282d31b44001415d8c46001a0aac621000d054630f8006829f1874003414d8c36001a0a5c619000d052630b8006828f185400341458c26001a0a1c611000d04ee2e88002826b172400341298b8e001a08fc5c5000d045e2e18006822b1704003410f8b7e001a085c5bd000d04162dd800681ff16e400340fd8b6e001a07dc565000503de2b1800281e7001c2b0800481df001c2af800481d3001c2ae800481af001c2ad800481ab001c2ac800481a7001c2ab800481a3000c2a88000819f000c2a78000819b000c2a680008197000c2a580008193000c2a48000818f000c2a38000818b00242a2800a818700242a0800a8177002429e800a816714dc00440b18a660022057c52f001102b62968008815714a400440a98a1a0022053c509001102961848004813f0c1c0024099860a001204ac3010009024e16d800081230b64000408d85a60022045c195000902260c98004810f0644002408583160012041c189000902060c3800480ff0614002407b8306001203cc151000101de0a6800080eb0524000407381aa0012038c0d1000901be067800480db0334002406b81960012034c0c90009019e063800480af0314002404f8186001201ec08b000100ee04380008073020c000403780ea001201ac073000900ce0388004806301b4002402f807a0002016c039000100ae0198000805300c40004027805e0002012c02d0001008e002802b000d00860028029000d007e0028025000d00760028023000d00660028021000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x178c1a088cd0652085c0fc879f0e6e1dba194c3f9176a17ac2f18341119a07e436f8216859b2ed41b98bad10ea1ce416680b917720ca41c4c39b184e0e5a1a1c34317650da67a28f5a86a33eb41178fae82fb40e40be4343804e00940158041008a00cc5da8043175a006c1a18355000608741a38bb5175a0d441cb839b184e2ee41b988750cda18bc4488aff17620da41c4834103f21c3c0b5882886ab0d541a7852117750d56013802b00822ed400d8043175a2bfc1a78bbb175e00cc0228025000608741aa8bb306b72ed45d68aff06e6241c49a896b10ea02f416682171772052c1ad86330cdd0e464148bb086ff0f5c25e435b86be0e5a166cbad10ea0fe45da8341119a17ac2f182cc86ab2ed41b983f9175a05b41a18bab068e0b245d98bb110ea0d44336866b072e18bc1af8bb9068223340fc873f0fbe1dac1c883ca859b07e410b873f017106ae4cd89a3072d060e1fa904282fb0fd4820411986fe2ee200dc1191492006c5c48bb282372adc55a8bc6816f224c5d9401b80862eb45da8aff0036046405b888d176502de5d9804500820464304811b02fa006c05b800300862eb439e8183017206ac0a58217030a1ac43b687a50f4203144f18b7916fa2f1c5ac8bb0859713542624281898a304c25d41ab90ea18a43374185976a06fc0e08930816f191c32b80b7188e1a9205ecbad10ea02f20c1c6450caa1a8a05ec74501732eb43b6817f0ed502ce1fd8bb4816306145d6401b82fa046408d860900862ed401a8045005200ac01280270032003405c80bd00360f1c25080b305022eec1b080b0818b053c06240c3830e060c3b440b1975a2ed457f8a49120e24d40588bb3175a2bfc43a862911261d141a286a30eda05fc0d540b1975e081419280b106762c6c60383c50186126a140cb81176502de32386570d4502ce0158029176a010c5d68027004a00d408c811b001a006430480b9017a006c1e3828117762bfc1b082cd008a02cc05b40c586aa085a059ca49023618245da8bb30c52224c34e835b01660f1406282ca86b7254c4a4893482eb05d45d640b78052009401a81190c122ebc102832508fe02da140c21d149218241408bb310ea18a444983ef0e7e0e545ad83fc82fb05f45c48bb2830b06240c2876882fb04640218bad176a0104022802b004e05f45c08bb2832328dc513839882fb2eec0b6c36107aa2eca08cc043008a00ac0138003043a0d1c2108bbb032204640be816d17122eca08ccbab02320d1c01a8029004a2ebc1028325180e02da0b6cbb506c22ecc5d6873d176a2bfc43a83450eda05fc58c816c82fb2eec28f8bbb176a0d845d98bb5175a2bfc43a873906d21db40bf8a4507f20d6c0be4355976a0d6c0ee8930865318cc482866f126a06ae0a5830c82fb2eec47483d702f905b65da890707f224d4578830d02da06ac2ed81f8850b136c260419188422eec1a38043175a2ed402280410056009c10e8191050a2eec013802b176a010c5d6851f06c22bfc5d988e9148a010c5d68041008a000c43a873906aa19ac3b68bb102fe2d941b389e2850b2bfc483873d16322bc41428b8917650a165d68bb515fe0d841fc81ab07922eca0c8cbab148a10845dd811900862eb45da8041006a0114014802b004a009c001821d064a0cec19488e906b20a142d585530f9e0f0c483836117660f940c8418196b22f1a0becbbb13d2278c1b783070976304c26240bf96ca0fca05bc01d0032003c00680b702fa02fc252818088432e045d9441d96b60cac0e2814f042d0dfe1be8c1b06fd0d6e0a7835a88271e843cc440399262bc2200cfe5087a3f9a1ffd02d09ce40ba1a6c96718962592140cbaf040a0c94243825908fe0a041a68c9113420ff647489e087f724fc4a5893487f32ed44998c8312610fde5018bc687eb40f4119903e82eb05d40bb876887e71c5440f439593420e521f8cbab0c9e197435143ef98ea21a21f2cbb512de2c0c49a43dd82ba085a1eac8750c5219b21e6c16b079705a441443c3975e0c941028b1b04b2301c1e1852117750f265d68875068a19b40b6862f03f106465d68aff10ea0d143a2866b0eda05fc0c887ca8787299c1404361944e0d821dbc1690ed50d0e5d9887506850e564cf81f8840b08145d74393976220a46398820872305440c1821687132ed4335836902a2060c1868388871b25b44b78bc68713085c466893086830d045da43758cda315c335428391d60a0a1b9ca37144e0e6a1b8c155042d0da65d6876b18ce1da21b3cbb502aa0c3410b81d312610d962048c1b08150d865188a3717720d7c1cc435b83a6085a1acc95f190625721aac043068a2ed21a8c87506790d3e5c08bb285ef0bdc5dc434d86220a021a4c2330a250d1e3058bb0868b2eb443a8745066d0d0e19e8121073618a451b866c8683240c19fc8c712650cf651386330cd90cde5d6857f15fe1daa0e2c9e1038a279a19ac71303f10cc65d787110f210cbe11286e50e821b72196c8e713c10cae4f48c8113cd0ca658e8b1f064b07fc5d74319908e0c3218bc96118fe2592188ca6f14e207e2186c97112d6085a185c91b16262572184cbb50afa25c449b430796d62ec2181c9f106050c161b5836d03ed0bde17b89c5060727d410b4301975e2b5c3ca42ff89ea2092095c12b025a084a17ecb491672130a17cc98f1326)) (q (ReplayFast.packedGroup 6 0x35a427180df04c6356c6a1828d09220994144826d09560a1c66a8bdb19ad093e6aa8d59049e098a06fcd3f01be350227ccf7300563dd20e7c1cf175913de07380e503ed13d643985ef0ce113ce1d78a23073513c65d6844101721f1418144ed9c0a1e9c70343db87b607da091c123175509ee5d7879f04f512ae2558ce8851f0a3c6b94033806640ca273c0332061138e1478d7484cb099468a44918922349226cc9351769134e8078b172021133672b88351cb1131e7b989f71ee9130672b883b1cb112de0028212896b3a4c1378e9089673c844b98f228963207c5d844ad872e2fc41d04485860a131a032c0650b3e2eaa1ddc30d090a085a101c203175d0e16137888711122ebc5d5848d00c609aa164c1731762221c5d7429593e627bc5e3429189060674232428b922615dc49942818e821d240fc426f976609bc1648891175d09be4498baa84d30ee41dd8bab0c0e1a72133c2811775097e5d78715018909761c289f71771096e3ac875b03f1095610e856a84a71d543a681f8821b2ed44838af9127504265d8870d105e208a005c255095a094c12e82611b62097c148828b0016096c13382691b2235fc6c98d3f04de04246a08d810c7a344a084cd191a5a04346a08d3f1b0235fc6908d23021219e45d5410d9a7634a469c8d4f1ac204346bb428b8516352414a81131ab90a4614a8113052235846bc800b1b2512b624b8dda84ab37bc6f684ad1bba09546ef44ad84c236b415d82c50553125c6ec4261855212b41478d7904c20a446b144ad9b1e0a3c6b98d691ad636346c08bfb1afd0a3e1308d5f1aba09bc131c2571a89098612b828b1a95095e14784ad0962098413184ab04ad12c61328d16895b124469344ab89562eac672859f19cd12ae672806519cd12a674f80071d41129e76c80051db512967738bb512163ba2251c4a317563e841df8fa289473e845248fa2893b40140b69006806700cc81784d9205900ce0198bba8933412c126904c8527414c004905485230a2c6a782930922099c695428b85221264132828a8933124469444979b9e2ecc3ae8dd0892b2ec438a8887104d0c965d7820b00a60c92151ce5705463962248cd21068e348a247cd7f1b0207fe36386c1042d07ee78d8f2f1e623c847918f15184a3c2a03fcbaf03f601fc0ff4487844e084a242c8cd127512065178a29178d11e6418882f0619110e7f284431fcd11de57d8af088eb241c57c8af082ef2ebc3ca8177026a085a234c45d10920e32230c9bf177105de5d780c502ee1e5222ec84b109e0c3222ccbaf112a1c3c062445189822eea227cbab0c761136446869c888b298c53281f888831db45d6443f920e2ed221cc74717650fd65d586a107ea10ce35682168863245c48c81f8885303745d540658b4201945d7442588da0f64202442387a6101c210c4390876084a20ec3ed07d607da1ffca4917550fd65d586a1028a1a721e2c9c117710e4e36186c5178d0dd655d8ab7156a2ae410b86bd06e71afc5e3435b9fca2af47f34329941e284c10b417584862f8c123416d96022ed2093c15f06c903163c88bae808b178c33640438f861efc5e3401b80362e245d94041842e2b1c5608bc6806740b481783ff16762ee2015ca071402085a014c841178d009655f8ac5178d006e013802b008201145da8043175a0094019801b024e04940148bbb02da000c10e835b1765030e5358a6903f102c61868934805300a405840b79c163882058c041008a009c01280330036049c092802b176a0dcc0218bad078a0dd4001821d15fe0ca45dc838908461cf405c402980862eb45da8aff006a010c0148033004e0094022801b043a049c0628bb1024a181c5d683f502ea030c0588393016e0fea1fac875176502c65d88b5d0e1a030c05888230fd20fd2062c027004a00cc00d8127024a00ac0208043175a011400180c510ea2eca0d5c5fb104903165da8373018a0dd20c2c8cd042d03160628b5b035610746298143030a27aa20ec41d14850d3e4f58c5313c904960928baa824f010c5d68bb500820114001802b004e0d3c57f8343024e108439e80b888432ed45d68bbb06860d845d88bb5175a2bfc2104127804e0104021834f0056006c01980450006009410e8127176a2eb457f80bd17650f365d9873910d10ede1e68bb0830b061410b42cb93922ee20dbc8e9163a0d6209dc3d10595049e5d68bbb06862ed41b0812702da2ed45d68aff14922ec430380c517622eb45b2832b13c604ec0c281b703f2085c389814d0e82208c0b5876a824f2ebc5da8bbb06c22eac09382c9175a2ecc5da8aff076d108e5da89050c5624d433786ab06190f2e4f58c5513d10ede5d68875176229141fc83b706ce05342ff8423084a2ec45d6873f0fbe0f2c3b5442583f218bc2ed866c8847238c0ca89e888432d945da8a4511d20d9c4f185ff061a241c49a4367818a0d9c335414d82a2053433543fd888e2f121fdcbaf040a301c19243f596ba0c441f9caab18fe2aba1f2c38d12690ede5da830d120e24d2061c0c3175905c60b883b687ab1b9c36e43c98e222a9a1e3d0190462406a1e2c87517650f0e1eb84c4872b3f947f38acb159a085a1aac12717550d0e43a8bb2859b085c46689c880370d0c0218027008201141aa801b175a2ed4001802b043a2bfc1668bb286530fe45d68bb50bd6) (q (ReplayFast.packedGroup 6 0x2bfc30cc4d918ee142230bc591163225822f2c5e509c50dc62cd81b6838b2eac30389e7038a0dc427e4615976a0c3410b88cf0219184e41885ff0a7518465d58a431756181c2cd828e8bb32ed42bd84d90bb204a46268672826b15f426c81350881183e2b882548c1b2ec4384882f0a7d182e0c5817b0a7d182628581170a290b365dc82f7060617b416645f98606085c46685288bef2eac35585fd09f917d626d84bc8be711b414845f19772234c5a383c48bcf2ed42bf8b070a15177e30184e28bbb28c42bf85ef10f619b22edcbb10e2a181c5b284b08bb304a408b866e8b7716ec5d845d781c2038c0fb41d78e1a14fa0e8cbad03a22ffc0eb45a1861a20f42d045d5845a08ac2d145d3975e2c7412f45d18aea09522e7c74f0e9607e22e6c1a103ed172e3a1873f03f117262bb82548b8f055c0b981528b8b055c2e1c19902a50e4e39f83928b8317ac35586708b7f085c18688df12cd16f652f8a6103f10eee1dd8bb48b7717ec41885b98722319429d43db95722aec10b43d58bee0f521ecc3d907b516de02380e3033600fa09dc13b177516d65dd84db045a11422d9c889176116c65dd84d7045612f22d7c2e505bd16b61f483e703ed16ae0e68c09039d16a60eb85a7840e082c10945a581420de21d8c3b114662ee22d1c31b063a07da2d0c38d106e0c322cfc8e30a61167646a8bb485873ef47cc82c28b2f3ddc7c445899e9e3da22c2cf4f1ec5149e7938f3c8a073bec78842b59df63c5a144c2890569140672e8e708923124472344ff9c62391a253ce311c990b3e1678e20852f0a5c6fe44a59bc637f224fc2971bed12766f18df68933125c2538e5e892f12442528e488923124424e8e3289230b3c24c8e22859f0afc24b8e0c857f0a5c15f8df8852f0aac14b8de4835f0b3c0d740c1859e03021ffc5030a010f1e29384fe85f7149c24f42bb8a4e0bea12bc257057509b612b8d6f04da12446c342ab84ae0aac1ff8d7080670f1c01944b5878e12d2254c4a9096915be7f18ff48ad73f847fa45699fc63fca2b3cfe11fe515967e18fd28ac73f0c7e845619f220b4a2afcf711f0915767b78f848ab73dc47c145599ede3e0a2abcf451eb915567a38f5a8aa73c7479945519e3e3cca2a7cf1f1e69153613a8f0684e739f4139454b9cfe09ca2a4ce531cd1151e72a8e6a8a8b38a471e400b80163862162c00b1c2d0aee6b782aa84af0aec12b8d468577350c6ad4293a08a0a4a154d0452091037e06f8e00850f037c6ff400b81be002c7014261850e379a06fc54505520b1415d80df04c236ba2a2c2871bd5139e1438de88527411c1494183a076060a019d02b006512d681480328957409427343c7a0060f1a254d001078d0b567ff82d489473ff416a42d39f3e0b4a168cf9d05a10d467cd835109463e9a1a8c3511f6509d6764827485833b1c16042b99d8a0ae215acec1056909ce7478272854b3a34152428d9d160a32144ce870511129e72284a59c5e127670f84999c12125e6fa82bf852e3782155cd8504d90a5e2488497057e0aac6d38d83052d125e24b8dd2892335b41ffcd431aad099666b826485b33354132429385b20a4c24c905085270a4c82c42d985b20ffc24c904e87ff0a4c82b43c7878e405c24e900c878f0f1c81042d585aa405424e900a85ab0f1c80f42d385a6128c7d542d386a23eda168c2d109463ea2168c3511f690b0e16184a31f490b0e1a88fb084eb0b0c16882751dad0b462538ee48587129477942c185820b0c13a8ed48587129c77142c1894a3bc215cc2b9058209d476942c1894e3b8215cc4a51ddd0ad615a82b904ea3b4215cc4a71dbd0ad62528eec84e709cc15a84b51d390ad62548eaa854b0b5415284b51d350a962548ea8851b0b4c14684b51d310a362548ea685130b4414484b51d2d0a262548ea4850f0a1c16180df1b560ae2143c4971bad09b613682c1056a0a946d4426d892e3752132c28d09220994144826d050e12aa1eac2230bbe17621dfc3d5077e0ffa1eaca1507390f0e5dd84d507850e4e11283d4824f10ec0934375956a2adc1c9837480bb01645d7805d16321e42022c62f008909e613c8bac84ef001413b44c38cde313c33a4197845210ec0b7820702be065a25fcbbb098630ac25f417182e22eb21f7c3ef1765150e3ca8bae8a83130c5dd44bb89762eea262c4c5177514fe4138bb08a7b208c5d8453b904a2ec229cc821176114de3cb8bae8a6b1e645d745338ee62eb21bcc379177114c600088c08a5f08cc5ba452b800a2402126c24d0a5514b611386248a53271c5dc452593862ee205ac347174e02d216fc00105bd146e4e28bb8845f08bc52c451592762ed2257c9391769054e112815286f70dec5dc437d86fa2ee21c0c3811771023e111808e807f087401f420184022eba118c231095d07f60fe8bae83af075c5d641d183a22eb203ec00300f907360e68bac83ab07545d642d7844a1b72003c00705ad144e3b78bac8a231dc45d6450f92622ed2286c76b1759142e4998bb48a1324dc5da4505966a2eea08ec11d175512f625e8bba89fb1a8c5d544e384461762153c6a717550a3e34e8baa84c71a7c5d5424f90d22eca004c0090a71012e0258bb50b0a2eb206fc2a701be36240898d7f1b02362c3598d6b1ade35641318d3f04a2350206fc4e3051e35ac6b4824f051e) (ReplayFast.packedGroup 6 0x1caa15fc2bf059e02dc1078df0870f0e1c2638bb88f5f013c03382448ef33dec1a8c7791f160d42380c7a30e011eae3f087df03f10e1e7b983871ee904e66c08d7f02721acc5d547a991122eaa33cc7771ed619e416847a789662ed22cbcf21184a3c8a161c59705850c2e474830a8f4b14ec630853c84ff2c4c13f47a192162ed2036c24100da091a3cfcbb11c8213347258e608ebb2eb42bf875c8c7f1ddc31f479b9fde128a3ccc049041607623cbcbaf0f3e1c2429a41c597621ca40bc81c4817f02fc5d84795933226740fc438585920e12260ce571cb213044228bc68f27399c7208e4a8de715cc12a44438c021adc10b43fd9fca3f9c22183fc87bb05e429d83dd13c905960b286f31759036606c80db03ed1dfe224821315961dfa3c8cf7f1fde3e347ee82d10f1f1ddc7e6478797720e045f2837a8f0b2224258478390e617bc336405580aa04923c0c15b04811dfe00182168a63239c298443380a61db2100cbaf04022f74101437f82ae0d5e1568240843f0d5c5e240578242015c08e42199c0a381c10c821f042504c63558432825f04bc0988bc480e32eec26a837e80d701c4035823e8b6b2eec3bf83ed0b6a10723bfcbbb09b61504262822b05b516d616d85b485bb0b74323477d8c721d0c2ca85c88ef7136c1bc4207975e05bc10382008e77094412746fd945a28d45e346dd962225bc35144d389a61bf2315c629049d098636e8df3175e2eb46ef820f04c237ec707456189a618aa16cc73b0ac10b0e16c873b05850d4639d835089cf1b742734289886e0a2215cc43705710b0621b82c08a9b10dc2a642878dba0a1a14bc6dd04c1099613286dd052d037e36e80de89231b741328490892f1b741328496893f099436e849e8933099436e84991ce10b3e36e8265059d0afe36e8265057d0aae36e82650555044e36e82650225151600585448953134c254403389a600ca25ac4d309690b5626982d48947134c251456585b215922b1c2d90ac50b4639d82d085a71cec7c982d28ef30b647df477785b23f022cec62f0c6207e2174c59d05d22ee23bac21308420b9c2034035839e00d40ea47558c4e1d542e84773842e0f6c46f8aac8ee3239435345258a4a31dc28d476f88fe05cc1354505966e14123b6c1fd181608123b5ce57054239623b4c5ff13c91d9e5dc83ab02311ace6c086b31afd18b669f862d1a811d7643d850c8e9b099436e82bf016e0b3c2768df28df3139437c47498a7231bc258425791121f8412b4747920624240fc47418a422eec5c08bb28e6f241c578406180c200fa162ca45147a0e22005c6dd058a1d046f8869d0e6e002a3a0c28700151a761078ddc85b33ee45368fba84cb2ed4132858305b110de21b869d17711cee7cb81291f291cde13080de8bf317e45dc473588fa1192399cbad008e11b4398c163039d0146028801b007d071e0e38aae8c87190c5d7432f83f2030c389832e8c27184c5d8472f80b61caa396cb5f16d61312395c047007d098e082811f04c503ee07d80f7051d1ca627e80ff051d1ac6626866e8d5f1abc3588bc68e4f2ee42ce85ef07890fd65d582170b1e0fd2392cbab0d5617ec27e472388fe119236acaf90da91c865da84af0a2a160c0b681ce8e3f101c20280ab08691c764748ab28e372ed458084d88e330b9438b41c989b20724285471785e60b7a094ca371769045e09481170cd5071e0e38aa68e230224109470b975e1e7c384827c8d172ed4186868a8e072ed41868217119e1452282ca5d0a091a26344851484f32eb43cf86eb04f2311429947018f3e085a327c9e10c9e27ac0a482168dff181c4f046fd9fbe15bc31586fb9fde3fc42008fd51fb11be605086c88def3f647f546f59c0a085470346019cae20fc72c44df89da37cc24e426d89be09320d5cbb1061a11e40d542578c0212c2089c257022609b20f2c1e5178d1bbe77f8f148ddb38143de8e06841f38141078e068dbf2eb410985a70092074230bc9710c2d17f6181834f065623842fe82168dbb36940b38da28db727d42fe89e68db33f247ec46d79086085a175cbb90b3a2e8c17546d595fe05b435a8bac8d1f1a3c5d746d38c8a144a346cbaf04be1c5434646d19c0a1ed470346cf9c5a38d2366cbaf17621c2429a818707211b2e5d78bb10e1214fc0c385348d93058c12046bb92e2186a35cc2810d291ade72b88431cb10ca67b983291ee91ad60b1840a82f314ec0bc84b08d4f231c29846a5862a0c3c0fb46a392c231f44b146a19e963d4a34fce050f5a381a34ecebb05d23af221bcebb0b3a3af221ac43708691a6e2ff82168d2b1b7c16b468f8e2a2c5412f868d820a14d233ec82d0cf91a2e10b83bb119a1a2662284ae8d0f2ec441781d68d0b2ed4469810c8d070b5c0fc467f888a11d233ec833178d19ee7b58f7e8cf33dfc7c646618c0a07e232ec3b91755195e02f85b685eb0bd416f4655821e03f4131464f91ba27ac0ee89668c970c0c4f34649861a085c46e89668c8f0eac1cc41158a1a0454288464598ba1102321cb1504bd18fe7e6863d9fba3fba31dc3b9095918d64748b1312cd097612e82128c5712a4251818309560aa40be8292886b10d45e24625821604a413146239062085a310c39d183e0e6230ece351c95185e30b8c7d0c39186e5da857d0c35187e57f84d88c3b164458c89628c37)))) (q (q (ReplayFast.packedGroup 6 0x2326158824e916718a431988b2917f04a4512839a8b3f232c2cf45f18bde17c23dac1e517611eb65c08bb287e7035c07783f28e4b1eb43da8216854f03bc0748131054e3124392458b9cae0a7472c456d8b16096c2b681f887e70f6c55883f311be1c3410b415782ae054a454cb6504fd17d65dd835f0be9228630c857b0775013646482168037006c026489995862b245e345d1917e07e2255c5950ba1079647484aa83c7078c0f244c99776132427584c48957290c3038b650fe905f6255817c90fb13242678bc486c7228444c41fb86c622a40fd456f915215ba15fc8a110fa0afa139c363115209ca269c8a909a51d36450887d0e99158645485608a4f0d8c293455786c6155a1b4c36306d1099643e8264892321f44508490892f21f44508496893f21f424f449990fa228424c411390fa044a05bc8a1016d15164508544801722840058e291c7d060e454818282fb22a40be48ed86c63d0246dc8a11c4d23664508e2491af0d8c7a148d59462160c33645f1946217c2207c16309ae103a464c8df0b7e31244b148c19486163c32448bf818622f63898aa691770c3435148b9948616544ae446996ca296c4748ab0863311a418c838c809b013401f48b796ce1fd219ec66d067a09441cb48b58c5204c433b48b397560ee41cb48b187322fd41d04623905e188a457cb650fcd22b60b184d7080917de27b839687eb2eac3148a430bee0fd2455ce631c5a13fa307c2991789161e2c3860e8b2f3c2c2cb48a9a06a2d9c81b43639e6e0d8c79b89951e710d8e5dc83631e711e4e7288792914f2e045dd48a58ce2310c33a465d84a218a432e8388854320d45d8429d85420a7410947578eae067c5d748a39772233443548a19c361f9470e489f977613541af84bc8fcb2ecc3f28bb090ab2eec28f835f00e112ee5dd88550975214e5da8a3110a515967bd8564913b1e3c7ee45cd83461732280c5010511226e46f8962913321f42768bad043204e415f424789ae091a44bc3d709ae1ad21cfc39f18460e7244ac3b901ba0e6a449c3b901ba0e7a448c4310d45223e1b783969103289c09483a085570aac43ecd3f04a2350243bc4451e3121ae5dc8a310bde118235ac46d0d6921a61d580dd0739216e487891303f12156617845085570aac08986b31ad5214e2ba84ae8eb31d6416b4851955a3204557484f834a069c18243b387660e9c1cd484d8346068418245db976222542ed47ef851a398473a456586a23f22152c715156501be1bc806f07010a362b2828c84e715942a38e5104e639942a68e790aa60a941b484450ab23c6416c8f2f0ace3d0c3f7856085131594144484b8aca0a922a5c5650a9521262b28272908f13541e8840c8adf3f541608fdd09a615bc7e485611f8a0d6c7f744d181ce016401f44cb899613443fb484189a2093231fc57f17591556518857f0cd907ee77f8f1b03f6153c7a185551eae15647b582d91efe159c168863f0ac11b3e7328793099a1b3a41ecbb5061a0eec2be86188a6f2ebc2c8853690772d9430287f4906f2ec43668c550d9520a65d888870f5607e438783908f8b38143e28e068c23184444a8baa904f2a9c6468aa8904b225438a882a9047072438048219fca3f9c566880a8a2314cc6228510903f035c07785f88a8716443d185428fa3001410b460386061f442ff832a851f180c147481d8e260b5a316cb81176517063168c410b812066362857b0cd5205e35e86c3072920565d88b57106614f22b2ce8305623a0206fc56501be203c6fd40df81be384a407ce051c0e37cc6078df090173f943bf8fe6900f18c42e848058a3e191e1af86468487047c10b408d84820234121480397022eca400c6070e511ff65dd82db0be91fee31b863903f11fde10682091789178e2f184e28feb278464489e28fe7291451e83a08fe3287c3d083988fdf3d5c7f78f6b1fba3dfc168878e8fdb377c2528bad1c1e38441078df109391fae1dc86a507111eee5d7859b0f751fa6444862909f90fde4fd83f68fcf1c5458a8aa68fa30c0c10b88e113d51ef65da88c90bcd1eee5d7889504bd1dde0a587bc8c5b17ac35586728a8f151c7278e40829719bc0a5866c87df0fbc2908bba8ac72eac6b4862d022510de3dd8bba85a70b4c21b42b985a6158a146c28d05710a1e1438e128acb037c70a44378eee1592160c7771f9d09d6160843704ea3c2238cc2c11e0911161608f0285630ac443e8bac84a7111412945ad802a16b21aec30f06ba1c622d2cbb909ca1692315cbb3111a18aa397c0db0e5d1dc648187708edf06943b745c78332171a145c28b17691d564898754865f034419742cf80b20b3a3bfc44b0efd14962928bb88edb1db45d7425784ae2ec230cc6191769129627384a48e931d245d847cf95fe07223e6c8d315f2142a3e5cbbb083a12f23e4c57b095d1f1e20e82de8a0b2eec4c88b5b0a0919e633c8fcc85a33e3416847c394da299c25e425383f2094c38787d50dd116b62d687168f832ed457f857f0a151efe4c88b5f13cd1ef60e482168dd31ba416b47558b261d5229bc7a30a6d016e02d81248f7712f404787b682cb101c206816502da14323dcc32f03f11ede1ef83e103ed15b62b6825487470ee41d1432f819a03243ea832e8f67234c2f341239756048c5ee812485b30b642b147b19dee3bfa167c0db0336) (q (ReplayFast.packedGroup 6 0x247e1d383b5073922865da8a310aea0fe2398cbb5120e22822fdce2d1c822ec446c861d0bf5189e18786268c170ab439841c7955e071c305821689c3138448f4a1b93ce31f44f2482f94362eca384c30d105d11665d888870fa61c22147cbaf1756166c521828f0c2211643fd41fb888a07ea09fc13f1b010dc65218370851f22343a585cf0ff60a3a52cc599100d295e18685bf0b1e0c5a52ac601091d0e8e06e83a293672ebc44689b2946f1c6478c482f8b22258a384cbb10e1220bc51b4a4b94962eba529c30d0c9216443514a51975e221c3a7859304bd1a0e2e78682949f31541c84a4d8342055a4dbc5eb136d292e2e781f90b32221c12f4a4989d22cdc25e42938e2a071a0c1c18305251dce38a882687e70fcc3b94a4797661f4c443824e94772b3c2974a3787223154306479f8f3e251251aca310bc6142c2ba81f881f72eac3038a4301f60952519ca310aea1e0a515cc7d0ed117b62f685ff0a590a162fa8c33050928a661984bc944b298c2cf4a1b822635ac50ac8730c55284e089849c94233c644cbcf2f11b522ae7af8584850b0d7c14245fb915617ec73080b7000a265a3acc3db0e39091626d80a104891b8e53287df0dc61c143ac4a0f9dea235a413cb6511d2209a506cf6d1efd282e35180fd0c31086e702821b1c0d235e15a898b09651c967168e41051114a662885288bc718bc2f1460f9cae3964151860e8e2f38143928e068c4f0dac38b456d842e0c0c296454b8c62031c2b642a7854e2eaa22eca6b0fb21172255c9090c4e12aa13ac54b04e9212642482748a9b152c2a642a9909215320c1c1830551155e46b85569413235c7ac48db91ae3d5a143c28711b5037e06f88da909739ec42548d99c2223620b2c4cf02c926364c68bba914322845da48b384a222ca4ffc75b13fd269e4d38bb28b3f263c2cf465d8c66197240fc0f3103d1fa63f48baa8b5b00442d645f1879e06742368722863f1e8418f424d8a2e09322caca610b29121e2438bb287a717c45dc435d87a60d723bec9090ef91dbe3b78bae94071f7c5308713072501f6024812d0416014c03e456f8ab60b642b74a01818626f24ffcbaf0b3227ee44386428adf3d4c7b68f7f0b1215ba4fcc35f10d11b865d5812f0dc22f124f8cbb10fc2181444380be93db2b1c29749e98e261e12364c2ad0d9127861af83ab0c411ea606e87a9090d07fe335881f03fd226644c8fe68f0b2ec430387848a4f140c2938f5493bf135c25e42ef85de0b7a4eec6a30c6a0194522811c93b71c4c454472991121ca22f2c6050bc9275e5d5888907e912660cd819903ed0a2624c828893ab30ac44a49d3868e14ea08dc87910de046a4bac9751fc9273e5618fe693532ec45b288871351273630280c286e73f947f38ac91fce0e5440b8ac306e5272e7af8f6691a30c0c1ed88d1042d23164628528934f1f4c4d349c9895e3214287418b97622d943868851031614f24e3ca3900491f565d887130faa14f24e2c4d70f6e12f24b4cf7f12d122e647488b893873f9c1ca8a8f0ed1270604b86c989ae1b224dfc3fd04e518f62b3863c937b216c48d81f893731edc45649b793ea14a2253c0b7094d26d67b38f7f0add26ce2c980c493572d944738a690fcd234647088d10a5526a638a874884c3098446c47ed8fda2362476cf2d11d921f621a887d099d220e6c0813d1afd133e2068bff080d0ade4418486849b11cc26783ad056e09320a0c8cd12d612ba09fcd7f027e05024d3c873090f31b4127444b97022eea224cfe51fce0e542258449090d269657a8bc68d6735546ef8bad175635a435982be8ee703cc06b80ef0ee5268624782be933f112420642c185823f724c6c7b7113d16563ea859486c735546ef898d016e00141b1410f821e19b23bfcacd0efd26266ef8bad175e37cc10789888e5f3c544c545638ac60aac3978d54933b39e442541fba04607ea207c3d10842103a123c163048d266e70788d8932f1b44221498d9aaa377c5d680b7057e1a7c247498b9e5623b24c4c49d016d2616115822d03ed2606025850a914328c4450497b845a1a924bccc6d15e125de57c8a5b18da2bc24bac9371fcd15be1688f7b0add25a6168893892cb02dc71b496191062eaa2b7c3510add257e05b84fe8bf722ac73080b70ed60862153c5fb054d255679588ed1ea5253e2c58005088522ae71b88aa929b0014247428d851a38dc73a88ab9c821e7c72588aa92973d9c3bc49459cea0a3249dc0b71c6e392a0a0c141178924e62b3878f0c7b18f42b049378892112c10948a1861a228249ac57b09b124ce52d8c6d162611d2498c3030c92085c1868c7d119a14aa374cbaf110e1c2a2a1c543175d165638986e884ab1fec0fc859504a91b8615e812088bb1b8438387588633117418c492f8e1a2b34554492d968a2d045e34929860a0e5a490c5f918a20b3248fc3ad0499247628185269237231c29848b9886222e2150ce570542396247cc8e111f12456032803e921b2e045d944fd9756290c30384fc9217056c0a949058af21ab42614901975a15fc57f80b891ff0eac2ee8bb491fb0d1c3fa48fb948a28fc25648f995962aa247bc8e1069d23d609884c28ed327d43b445e38fc2178a479cb87176523c65d687a30af21102477cacb0a550fce63283f2821f043c33848cb91d222ba2f1c6050bc5) (ReplayFast.packedGroup 6 0x19bc051812906f11dce3a98bb2879329ac58a83c88ed327f45028bc68e67124452a85008e3f1dac10c46f5947e0cb236fc14b061910962d382008767058c21241df8382077c5554271876625f413846cf9c6a2ec472886ce8d272c743b946898f4224441c444dd84a20e5a12ac43104a90b5e26e82d68c970ba44504529894614a213ccbad0e7209e21d1c3ab074518de5dd84d707a212f20a4c143029214921eac3d5042d182e3a3859e8bfb25c43e442899c860a222e0c8991fc90d5e04b8356876b0ef41da87f68b0307dc2d184d08af328c40224573907216822aacef512390ebe2f583ae8a5312d40be8a8f03050bb600682db0136023a10cce051c0e08645d684ed175e1bd41764519868e1a4c08e4513975a0ac40b181ce8877241c589843a842b085422044f18c162eb2270cbad055a1cca233c8e9116d10ee4748a4312b909b6239826c885b0c4c32e43e582f2192a1d9c67d12fe09c21d7ca310afe19aa1d6c1610876101a159c46b0a320acc270435782c60d5a1a9c57f08810d2609488b0866f147c31d430785f22802178cbb5120e0f9214fc26f053d0a8e18285f685330da42ac4283885a3f5210fc9850ff907161638008830b395c72c82a30b160a641a9821e82d3175c1cc4135826a2ed207ac87f052902263d18512807f00fc5c08bba80d32ce4166403f970e00fa021c98513bd00fe5c083d715b605a41b78aed15d22b8c0c2816906262a3c5718ae915da0dbc56d804317560ee406e8bb509e607140218169151e2bb401f804302d22eac1898a8f112a03741d983ad176a0ee42798aed0906213c232836f15b6018c044885710b201a45da831307720374279884f11a6142c2c084d101320c12034c4670132135c182805109a2160407a84d90392048c0908971152a0d1c15e82c711d60bc41ee86e10e3e10d4183828302c201a41a441c591d207145d84185875e0dac0218bab09e221d41898a8f15da2b6c3a2804317560ee41288863117e17cc5da857f12020cdc2858185118e05342f5859d0cd605141db44f189e2026427b44f190ea0c4c5478aed15b61d140218bab077222fc2f98bb50aaa24042f58184875f23a45da8a31038a2ec2175cbb514621ecc5da403f81121d145d583b9007d01a60348212838b2d940c58aa70e1a20f20c5cb650ed106165da830d0a2a186c0c2416995b62ba41898043175605a44748a8f07720e5c07380e504a218ec458812900c617cc0c58bb110ea2a3c3a28b6515c622bc553870d038a093c3f289c4838b0964137881b0eda2794181857909e1062e5d8899310ea2b8c36f80c90ae619b44d782ea82d3010c5d58a8f0626022431385b10bed010e5c083d70085045618188f7042d01865d887ab0f09017e3148875017214a2021c313151e2ed457f87450be6010c43a8629146215fc48285c10172085c57681c880871a240218a8f06261d143448bb515fe17cc26b811516fa2de4436885d10ae21645218313109e0dac5718ae915da2ed457f8bb10c0e05a404c83050bae01842c0861916ca2ec430386db02f20c32021ca4306262a3c5be8ae916f2135c2f98bb515fe1d145d888890c0e010c5da86370c7221944f48a0080871c1c25f830713ce27cc02180b902f215dc3ef87e1137900fe427836b09ae0c4c2f98bb515fe026418285d700be014401f84f30b02142c30c850d0172234c1868167080e089c21041699762181c5da818b16ca0cac2fe8295130e186a08acbb506262a3c31d84ad04ce12f4522830717621f943c288890c0e05e40e283af13ce18dc31c885d118e0c0c0fc816902291a261b78a9e8a5321d447a4393946215fc1fc42ed8422084a021c9ef060615f402142eb976a28c454b42d7850608fa044c08917022eea0e2ca45077207120d3c2cd060614a2048c1a71531022618980908107020c044820085771a245da40918a3e024214fc2590f1209aa14dc2d70726059c2054283853e0a6c109409191e62ed41eb8aa31756018c5c082e909060ee404a857f14622ab40488a6105d60bb415d8283013217dc4278a9d08c92ab65da8483152a0fe464284ae8b8f08ac2e3404380861102552c5390a7a31c45d8463b862618ea551c51f17022a7c1eb82e909060c4c427846502da2ed4518857f15da142a54fc4d707ae18a443a851f097a2ec444487e5090d1c1e3f2824e875f279c5da81c502f2094418186210afa18941d7850e89bf01942e441a5894a266c26f88d8811705840ba808b081502660d2822b02e6242a04ac09501320d2a34ac7070d29273e4e78fe48bef0ee42fb4a9d82da0ba45da8a310afe0fe254cc1a503ed2a5e5da857f15fe216c2854a9580c60ee44b9834a951f14845c08bba951b398442547f9890e1fe42dc4a899562319455649e997622d944f44a11888a2842542ce351c6e38b44c48887134d0fce52d83f2950304a44588baa946718c45194a7b80da084a53cc629134d03ee5d5888901f516e62dc8bb094e721fc29f477f8d6e1dac3bf4a718af619ba36fc98f13262d9447485d0803b007436f486b991221aa36fc019003e1b7a533cf2f0aad1c9628084cd0e491246392849114cd29be2598ef694cf13342804a6591a622b2531c49d0bf5071e5d78bb10e2a1a3425881c70a7d247678584b31239071e0a381c694c317d4115822d09ee1faa52ec59d134d))) (q (ReplayFast.packedGroup 6 0x221c5c38e4113f22ee452989a70c82194c115823d047624a45da8459120e185c2f68acf92d62b3a529c9f9177238b41158e351c96398449489878d6e18045da88450e6228e457a84c092531a94313892891bb1fb45d9828d13122ec472081f3148a0ee47368945130e2ec444387e5134e116446e49879c5a38d47258e610c021adc4c348dd976a241c529883111ba1e2c32b48dd920e185c46e835911c61c042ce48dd91ba10fc4ae4987976a21164838a5284a718c431782528c93241c32441f397622ecc58c8261051a26240898d6b055618a44448d550fca39b44d38911128a38b443c886f0cd2197c3338e351c82392c7308e571cb2180435b884515aa2b8430381f293072ed426c830c83e72ed40e484d9042e260c4c3810b178e07cc3544703861a24d43814aaf86be04ea03ccb0f001a01e45d68aaf175e09841468989022635a41558d55059e1a946b58bb314da168c5da87a1008e18a40cd87e5162610ec4bc869702da144c243479593d21e52359c4f70bae1aca557cbb107a229b446545fd8bfa25c42bd8aae961f0f7c4c2494f9c5a38d47368bb11c82392c4a2894f1cc12c261ba866e9607168c25645a9975a395c3b582350b512c0611e823b0b552bee6fd899a955739b44ce428d9cda0a3252cc88b0cf9008e0108023003e135452c4aa99556323c55447cf976a15fc3e74911976622242434777976a24445d68bb515fe1dda57bce4f1cc90d4e57f835295e7220c4a7472f9e1612cc3974777976a289c2bf8901026a1dda55cc313157119de2f78676854b2c541524a57920e295a530c58f14c12b0e4398ac2957b2af45d64aeb97022eea56fc10b12cd20ae10b86230bfe20aa55dcbb11112181c0bc42ef8e1a2aec52d8aaa85c30b841774add90de2292569cb650ba3178c2e84ab98f422ae2568c7691ee90cfe518833e959f233415d4ac58062084a561c5e911492b0609a821689571d6c25547e397621f8c3c24abd8afe143208acb6716be1502079c0ef01ae03cc5b281148b9726444ca89de83af2ec441f81d680bf2ed45d688750afe15e45188393068223342e5805e8f03135c3c04ab992ee2ed2406cbab148a181c3f4417f82fe061c406499f83f21d1c4de493791122eca0afc4d5126e267c1b2815f0425267e173899e955f31e426c4a4f8de2293a556c15b002e261426b806c923726141f58266828f14fc0a384b0886b0f4421a840a87270e4c5da45ed8c460c0c2f68216835729a448d404d8b761a1c0d5804c95472d944748aa88deb181c5b286f4953f07945dc4a9d877a04ba218cb1308622bc2380cbb10e1e221c31186568da72eb439e87010da52a6627c800304b92a565c08bb2950b184c1864a7997622ebc05f85ff16ca1c5441b868d042e0f6c4708ab28c732ec45b281c680370c7400d4127824e18e2532c31d059d29864b883168f130fb418246a78e8e1a9a2b0cf531eda157c16c85670f121582455c35111563df2515c51f06260e8a3dfc5ff13ea2d7c4c88a2b0f7d297648b8a2494532eec514845094b30f4431cc213084218e252ac8170b81293e5d685cb0a1928fe44383cc89872d945d842438986052c1214a3585d2299250ac03f17590e8e1af83a286632ebc2cd8b1d0661283e2f088a491732ed445c85148df30ab437c4723833a1c8a3a6c74d057e2eb24efc9df1775280635b8bb08d5718a42f58a310d5610e62bf88750ced0a1e1438e0501be0a5c6ef8ddd181a381a0d6cbad087206b227dcbb116d213ea4feca3517690a6e39f829a80bf017c5d647218fda2a120d3c1a717710aee15d872093df0ee452288e906b1095612d82548d73033435c4581812216024f3cb81176504d609a8bac8087010c5dd49c594ba2eca45bc9c517751c2606a87088f5309443d4454b8196152a140c0d105010e7e51e839e900f031c45b4573818e201a0fac1f50ae50bb611682ec8a2721d428945fd8bfa2ed204cc3e9013126f63a78a58932728545d945e593261792142c285177526de4db8bb8935f2e1c5d9491b931e246a24dcb1309351e963d28bb08caf2ec4527853e8a3309bc28c4627862a195a1f3c3e70c4d178e4c985e2877f04a41df425d84ba3dca0d2c1a50fd9006600f8019043103ee07d81f8806b102c01a81d48b5716ac5d6497f941e2ed237fcb650dfd24ae11484f8924f2eec4c285f48767139417283b2923b0ba426748058b462012482c3d70be50f661ec85f2817b2eb457f857f01791d7612d81f910b61fec2e44281975a0a0457f875c8dbf2eb44388bb502520eac47a857f0b3a1b7c26c48f787520e943fb439f948a290c214839e8c730b9c267459392560c34493814a84bb3dd41c3825c889b2eac2c9863908991c4634088a4806b00d438841c18ae600a20dfc1bf0382142247acbad0ebb1b943ae48bb97560ee403180568e0b2c6445d46b98e0a1ae245fcbb5061a241c49a86149173310c284421584160852403c91304b6201a45bcb1311712266172840683bf077c0ed851490db2ee426d835f06f1080e53c8bb28063080c018826a839b2eb4156816309e230240e6485d853e07f660481fc907329b41eb8b130e6d1ff65b285ff0fe919c635180f70c3119be439866f0ce215ec2f483da8f8f1f1c0fb47c9951e2eca3d9cbb10cfa1f4c2dc47899fde3f743c782d113963e0233ac4c30cea) (q (ReplayFast.packedGroup 6 0x22ba055c70f00c101467328e411c9d00b60288d6b02261fb41468989005a2ecc4748bb116ca26ac1e48bb5133e27c2049c90711d206ac56940798bc60c1a02ec3b901ba24a2028c079175a1f945d88051175e09841468bb30382262431488890556355402e819b033a067c4c28e6d049e2a3c5bc8b7d170e080c4a286690cce02ac71687a1012638d45da8e411266392c4568e610e3600a472c405d80a209841468989055635545d88bb3111218a45d78e6d1c8225141018e2d1c6a392c730860100ba007c002894f0262163c0fa40ab81ba0b3c16e8a9e80bb2eb4156858b009216a2028c7e50bb500de58e87ba805b2ec4028807700f2377c5d6802d1aaa0aac3f6828d176626244438a8f00ba00b46aa82ab0fda2ecc3f28051051a26243a98887151e39b44a28ddf094a00dc03b8079175a264c31588790bf612746f8819b0c5a2c645be83050c0e05e45da405d9ad60d8c3a6849d1b0235fc09c88831be21b1c0cd894f0c5a0c1402e848f000a084c11c8196812b0aac24e402d806e02540288bad0eae377c3f280ab033600b40178baf1be22ecc06d8521105e127443986470fda291c5dc828d0c82194c32680b70d3e1b440c285ec815700dc05581131ad624dc10140ab8fda0a34055898901aa034c2c8843f0e0a2ed2055c05100ee0c144c280790fca26245d988870a4221cc243843f0c5a1904329864d00ba02ac0a085ec81572ee41d582e50b49025673680db128a02ac04a80dd1c822ecc1168e2d175a2c6410d87ed151e2de45be8e3514a6392c5228e610c021adc4228bb4815709841468989022602ac6b54095975e37c404a4185887e0502055cbb3055618a46aa8e6d128a01e43f280ab1c5a304c71a8bb11c82392c4888e610cd2199c72b86010d6e08d40f940ab976618a43f2887312222ec204acddf052e37ec5d6821b14c500de73689451766014403b80791bbe2eb43f2822d1762390411083b90d4a00dc116805100ee088435283b91762304c5d98ddf052e2eb43f282ad01ba2ed43ab80950fda0984089882f1ad62a3c3158895074624a41b0888f0cbe198c0818bb91be2207c3038dfb1336381434f86d10e2e06c42b68843047d02560288bad044203741dc822d1cda251403b8079051a02545d68bb501ba08b403b86a507722ecc6ef8297151e0e8c4948361111e37c46fd823d093a086a04acbaf0a4224a201bcd5505561fb4252828d13121d5c4438803151e094c01682510d660c1439089a711920bcc1f388b104ce392c2fd84ef1cc2127472b8e591be208d4031848d069602540c2829d015600dc2d542539aaa0aac4c48ddf094a08b403b86a507722eb41c4839b111e0e5c0948305033637c45da849d047b2ee405b85fb1c0a1a7c36881b3146a069a110cb871765036e5c38bb280a3014406d8e2d1cda25140898d6b05562ecc3148e411762355460980790fca244433486670436098471a8e4b1cc2395c30086b7046a07ca10dc2ab1aaa044c6b58bb10fca2ecc31489110cbe22242cd81f58c0e290c35441f3976a241c18689830e3612bc57c82e90809036e5d88051022635ac3f280db176618a448840db90e62eca02ec7e504ce2d9c306405180f2377c5d687ed051a2ecc4c480511be2127405b80190da2253c5d881f51ad60d8c0f980db00ba2e1c3d08bb30da200644a78bb10a42221c7028e070442086c34f8b81134e1904329864d049a08f41af89f9123e13241de8bc4847b2ee40a085ec80bb1484368869f170e036c395821d110e191c5dc85ef06061d444d3805d0c82194c38785ed0b3a0be446241f38fda2ecc14689891bbe01446f8849d016e1b4400c894f176207044c281f3061e148444383051166269a0f9c7ed130a2ecc14689891bbe01446f8849d016e1b4400c894f03ea35ac1b18bad176207040f98079047905060a08bb4847b3814703822104361b4434f8b87060a2ed411e88870ea20004439809317020aec129870685772e1c06e824d151e247c43e84ef04cd08f6126852101ba12b448f8647148a0ef45e28bb90c921efc26441f58fda0a344c48ddf00a237c424e80b717661b4400c894f0ea21f944c9402992de25b40fa80290b4107060078017130904fe3818bb4824f2ed430086b70e0501463f68bb3051a07cc03c88dd00a2039c7368985128a2ec44c4888704a239043908e4b1cc2395c11b82350d6e180472c87510c5a1f94547836b04ce00f45d680dd002e304c5be8d550e7621e415881270d4a0e3c049823d10d9049e5da8881120e168415d82e90b5a0b7c30b84170c2a133a028c8dd0fda2ecc14689890ea207cc03c8ddf175a1f947368945045608b45708bb51aaa049c182835f06de07045dc86a500a228c44c3894f01aa035c24782bf0bb635aa093cbad0fda26241168ae11aaa2ec45c38a8f04562ed43a8862d1826377c1ce839704ce241c2d186a509de13ac36e823d137a181c3028bb91ad619fc1d4874d0272220c09f8471024d261e5dc8ddf175a264c2f784591ad6207c4d046dd93122ec45be8b79151e221c31681c102f22ed20e0c35f047a2ee20bcc90717621f9460982670e5a0bfc0bc84b10f161b74351870512da070211ecbb5120e26245d88b7d16f239043f68ddf175a261c5188e611c9638d43908e2d0c5208f411d84591ad60afc567848e95c32ec45be8b79151e) (ReplayFast.packedGroup 6 0xe5e5dd83970b6225ec4ef41db96ca2ed4138862311c22aa40ed88b88fb32b9c56c84d88e03019438047d7976a26ac4658a6b13e2267a3e6cbbb130a0a123dfc7850fc61f9442a47bb83f2096c40e477395062a1c28a47718b4611920b2c2e902c91d5e2d185f08b4b16945dc46e98e721ba21cdc12907351bfe52186fe81632ed41a580b08eab3c0415a475387ae11b4105815e8e9f11b4456474d911220023a5c03f0c4e2eb20d4c1a90ee62eba1e6c3cd176514ee29d87a50a6e14f2394ca670b2e155a15bc62910de0ada16ec0e105b9086e6f8821a8e4b265c35b85978b2e3c5202dcbab01ce016a390c53b053e2a9238dcbad160e2af2289c875175a11b4289471992a2251c28a45838b062ed238bca6d07a2276a155c2ab1336236440780948dc3181c37041a5834a2eba293c5271ecd12fe51e84be8e13129c33986dc8b4b0eac2d2470393361a74089470180c603121e6c8750799177e5d7874f136507765d68b070bbd074e0e981dd0a111b8652187f48bbf15dc2ef46dd9c82257a368cbb50afe289c26c43a7874e1b8235cce4b1519182e30581f88227044c4cd88d9101e284a10dc5c71bf6236410d8ddf14250f4e5dc88d3168e21ac1e94545892e35aa109c545042509962e382648d6f3cc446d46b39e6228222abcf310aad1ac67978a0881b71c6406d46a98e323c6a222c44501b51a9e2228f1a8d3f398c42546739cc62512143c2871c7119a61438e3a80170a1c00540df81be38e2331c0df1c7513fe06f800a894b1d3427f42ab85561292273c2ab09cd044e08984a4851b291414646538fc21f7c525465181a21a9a327c91b177514c63ec8700846b29a429841fd83fa2eba0cbc1a1046905ce0b981968c9b2e1c5d9433f867e2ed231fc3b91019187e06886b88c2b034c384454b8192152a308cb811775006e073801a8c03003c55641ab921e06aa2fdc0c9100d15ce06585728503033414045f3921226f22f2c7d70bc90b265188bad017a15fc16445df975a21c452742138a8e084c4244475963211d22e3c11309cd16ee1f187228b532ec472084cd15ed16863038b651049167e09581068af309a41cd456d9766125e444820286632ebc3a58baf111a0cc2144c497051115562aa8bb48ac70d1c5b38a1a8aa32eb45da834b017a1f3c10b42439462090a288c5111759153e189889486cf27d40a28a1a82872ed426c8971061a0d9c4f28145028619aa176c01305d9150e1c68bc7161a259a298c9170a6114de5d7826f04b22172232c46d0b9a119228bc5f31429140e4838bb4897f0d8c327427b975e2c742a1827b042d0dfe05084db06fd12e652289f886ff08ac1bf42898e4a0a2225bc34709631c4c258449d866e2eaa1abc015001a26141ab448993922ed223bc51707520e7209cc139110612dc247443f825228641ce43e9976a05b4236863f07f100d61d1803487832ebc58e8a4a874702942024037806e2eba1c7cbab0ff61ca2127cc5b049d06e652f859f03721dc21b1cadf12b90d2e2bf814a86332ec43e988890b750bd65da885b0c3d05de12c817311522ec2074cbb3176a234c22f831d06362b6c576852317022eec4c280e914920c141b78a25044a27f45d84153928227aa0a4cbb512e2282a074cbb511a62b6c57688b906360c745c08bbb130a148c22f846315d22b8c5778aed0292217c17a8a25176a25ac4b88bbb130a249c5b3831916ce2eec4c280e900860c140ad815304b209fc5d880990f562ebc2cc817686330c3418185cb06310bd626b84be82930c6c18e8b81177626145bc8b7d176a118c22f85230292010c26b8305097e056c0a98b6704b22ec411c802913e628ea0a4cbb512e20c6c18e8b8117762614291845f124e0c3418184d70b9612fc0a482f48633052450d42f596ce286a179cb7d16f20c62175cbaf0fee067410042cf93462eea164c8730bde22d215fc98b11da165c28140098782122400442bb94b611da146c60713c509063d08313176a0c3431a423d86fa0dec09482e9095d08e65d8802914e60e3211ac3ed02ad0886358867283fb150c6308536838320fc5d841b386de264425e41b1976a28c43e741a583fa09aa081c46d038104060808ddf10ea2eca080c10110e62eca080c23904c204041b88bb482032ed44018bbb047a0d7c5dc836d18560dbc0d281131ad20ee415882970556355433486510cce08e45d68261176603743318b870eaa135c0d88103020202741cd87a1062a1a941468225046a0cfc0fc88590bbd06c61b582ab1aaa08841b7835f103e2ee41558d550c4e0c542b18df11bf6135c4cd8e050e2e06c40d989b7048212e451a422184420c1211ecbb3151e08f211ac7b7175a05b436a81cd137202946f88234851b1f345da4253825a0124083423d834a044c6b483b9055635544018bbb176608f40d281131ad20ee41558d55062a2e1c256423d847a26141878b87095908f60d282ab1aaa200c5dd8239175a0ac44e088b6847321d45d942359bf608644cd4221930a0dfa10dcbaf1be213b457d42138d9e26720f9c1290c4103d65d88657111603d20e0c3d71469067e5da857f10ea0bac2bc885a832f096416480c4830b24ac12e417995a23dca0b4c3e90b8d04c61d5816881b7153c2a885971e3100b60168d6902261fb41468bb313122eac3148bb10c2102de2d682f514b6))))) (q (q (q (ReplayFast.packedGroup 6 0x21fc26a8bb5120e0d7c0348873155222a456c815303c62ed4034890709aa2ec444588e916262aa40a988a911122eac43f835f04de21cc0328199033601fc191825d1762088c3028499059214f212ec0c301ee09ac40780250d362a920f1c1e30f1a09bc032894907720ce419980ed07420e242d784cf09ee111c03a88f70409078e19181db106217fc55241db9626085c4e3864882a72ec4563892f047203b4267407f97560d7c0d783390b5e0a8a020cb1311d21e346f9885d0b8e37ec381866917022eec1af84d50b52002c2a3889f155609d45d888891756222c43f84c516ce3f145da89071fee408c03484b31ebe09bc4398065034a14dc03a842f1faa22a45c38b7915b23e1c0ed81af1e16154c77a887714ce0c8c03f878d00ca14dc5d888a911d22aa4589888b10fe2ed448380411762088c3028499059214ea020c0c301ee09ac40780250a7617fc020407f80fe0c9412e84490ab20b6431e878f05a23dfc7b589971e96024c4508671137626c40a941db970e3e1c5d888a915b22de45348a6b1faa23a4554890706be12cc7af8873116204a41d58ef5101a210c2228f4b06d2078c5d888a915b201944a487d903b603dc330853a83c73c2c43b81e2864703fc085857b06c603b452288690ce90b26172862311f2133a0d7cbab07721a9407281ae83c7265c7b5855f05922ec448386051002042440a837303c613e429486348593030c07b82f1158e06b20c6cab5156e0d7c1f583ed026219bc09486fd116225820bfc44912ea0d8c5228056820b3d2c4cb40ed85d222e2034cbad0e8a2ed45d6887300d22bfc07e406981da2ed403480bd05020412034c0ed176a2ee40348bad0afe177433b80bd060609bc3408065175603740998121148a0d541a380ed177206345dd83d708ce0cac4ca8266820b18c45dc8a310b3a0be446381a680d32ee451885ef175a15fc4398b3913220f14463817f00d2041440b85110dca16720bfcbad0dd605fc299429f93161aca076c0ed121a2eea135ca2d12da13620f8c129075602c20d7c03b023906b647484d90a16250418682e90bfe1ff4437837a81db0d7c0c68bb5175a1e3403283450ade059c1eb8b8107862ec44448bab170e218c0768ae911fe06b445840ed976a06342b7835f17022ec41e18b8711122eac1eb8873175a0d140b380bd120e1e340328ae9035a03b4458830d02520eac1a541ad96ce09bc22d846308a609ac14f8365083209fa0c6c33b175a2ed443980bd0e8a2bfc07e81f10592218c1af8bb509aa2eb457f8745107221cc47980fd017a241c2bf826f00ca063451885dd0cee0c0c3408bab13f203740998a4506aa0d1c5c084c516ce158c3fa89b1127e24f20c6c35f176a13545d68aff0e8a20e443988f3017a03f427c833b1ebe1e346f9885d0b8e37ec3818065121a408c44f84c50ade3f147c38f4b09663c2c6f986690b52002c2a38aab04ea154c1b4855905b22ec44448bab11160d7c26a8bad15fe1d1441c88730afe11040c6834502ce02f44838ff704de2c4c5788b7914d210e436f888d1162265c7b58f7f05a21e3c31e8fd5084e10bc20d826b113201dc017831f035a06bc19142c997022eea0f8cbb914620de45dd80bd10e62eb43a28aff01fa2ee45188b790bde15fc220818d0502241c137806507760dbc40f85f9059a069c1648b41118e167433b81f1146221d43558429069507c61b386c103e204841c68a450c690eee5d68aff0e8a20e405e887301fa2ee451883790606241c2bf88250c320eec0598677128205144f18b6704cd0de65dc899100d10cee19d8b8117750cee4a98949176a2eb43c6833b062600fc5dc842d06be03b45da89531292100a076cbb9175a15fc4398aff09b222e426a812906c20ba445883791756028c076871088072eb457f86d08677254c4ad8bad0afe02f43a28aff08062bc45c38a691072254c032833b12a6252430c433b97720d7c36f883f06760ccc1d0483f84de0d7c44f86df0c422ec401e8889175622c43528077107d223677a887690fb0c4c28b4843946601e233cc3fb0b4e13dc45d43bd9dfe3f744218678869322cc1a441c589de0ef40e2477b86be29b41f083d1115213dc386881b18ca0e7458988e9148a0d8c437466d9dfe210a1a4c3490cd90a867a48f5f10ee265c7b5877b13163c5477f87ef054103f608280fd088121be01589e290db2594253485d9ad61a5c6b446f190863bd477f456f975a1bc41a245619faa3d2c7858f15131615842b78fe51fce15545668acb091e12423b7c5f10ede168a425cb8117752126491897890871aa43924677946219da21ccfe51fce273c21c8ac90df920fe03a826a905f220c24f4825976a0d0447a859c8ac33d2c2b0481d817202c221cc5c1072a17a435f84388e372eb4378871a902f03fc07e86768a533fdc259893312b23f1478582d910ee159c4cb852890271b04561480f8c46204c4088a59157e2aa2406c0ff14e1201e5c090229007290451c87b28f23222c43f892c8f0f2eb40fb85cd09c11dee5dc8f49098e3d4c4da46c5902e0e5436285c08a533dac3c8852889d713bc2758bc4870302843bd437b87021e1c1bd80a3025221cc33646b79dea2ed415a88d70d6e1582034c069177120064398a0e8fdb16a471686ce8fc72eb40d88ac08fc313a451446a79dfe1a9a33bc8730ced) (ReplayFast.packedGroup 6 0x278431081f3126625e419383a50752029c0b687f7081608c40ac812309d504de4b38a45077e21a4053813715f204fa09bc4cf0daa03b2091c2bd035d02ee0018bb10fa621cc243400b81762ec4317863101861f4c001800b01a21c4c3dd8bb10fa61ffc32b400b81762ed40058bb10c6201e205dc00317621f4c05d411d828e085a08cc1a9033a1c6a085ca2703e5029e5d88873175a02f457f857f0f9e029c31182170b7217a40a2866a80172a3c00540ff857e3d4a07ecdfb0e05002e005862f0fb6000c43984868017002c45340db97622d94343400b97722ed4005893301b61f943ee885481b7002c5dc8bb5120e2c4c52d8af906be23a4499800307ae13545c084c516ce1a1c3098ab1061a29fc45c400b80161f4c5d840ad8cfa195a005c0fd176a21cc0018bb9170e002c056890706be2e0442a83c316ce184c343830d0c6a291406d85d509b903f65c08bba81b721cc24340ad885a121a005cb871ebe2ee45da8003015a083c589890701fa2ec45b286130d0e002c46080db14d229ac4e240db9ad6171c27f8bb116ca1a1c309830d120e18d45228bab1e1613345dc835f162623a42598ff71f8a3e1c7a58fd512f222bc57f8af515fa37cc1308ddf1006284c334834713a225947ba80bb04a2201c23b839d13ba39b41d282bd058e3bd44df40bb90e6121a005cbb10006002c5348a6b1389002e0018bb51772241c05d8ef50666307c5d88b650d0e184c2668e4106be2c4c474820f1fee3f147c38f5f1e963f54439806512f222bc4548aff1be6098412c8ddf001619a40d285490b52153424382510c52201c4f0862108ee2eac6b58e6d1aaa0e9415e82c7142626741fe8965088a1e7c1b486f11dfe3dac35486b70abe124416c8d8101fe036a07ecb811775036e7ea84f9072a25a205dc8730cba121a056cbb5000621cc5d68281017a2bfc3a2885b01fa2e045dd835f17622d943098217015a2c4c218864914d21cec52286df073902b61af8873138a121c461825103e62a5a053c10b126901fe09b812280d323a45898ab102f609fa02bc3130a3e2412001c85f151e2184001404189d22ee451882e910d61c9a001c04100fe0f4402b836f00062ec45da888917562ee42f18a310bde09bc439806511d22d940c58863102e17e422e8109060e210c1a380f70f5201a41aa407f97022eea034c1330ced015e020806917021e34137806504ce10bc21381a48083000c5dc8bb510c62ec458988e904de01944448b6501262eac07b8a3301ba19dc099812106aa291447e400380d21e34137806517022eec001819d00820f8c1fd8bb111122eac326805706360c74493405788fe2eec0e2820d04120f8c1af85bb116211bc1d284eb09961312020c04100d2000c5c08bbb176a1e340328057176201040018b81176a2e1c03f831b063a249a03fcbbb11122eac1af8b13116204a41d5888b08d22de44318b0880af29b4589845f08ae2e1c5be8b7910c614dc4288375031901060348003033a2e045dd835f0f1a09bc032885507ae11b41e18bb111122eac020847f0ede0fec26484ef034a00f401d88f7083204741b283b5037a09b2020c0691702000c3268bbb07ae2c4c474846d00822ec44448bab111621fc5da890706be1354396878d04de21cc0328b7910c62ba456d832304fe2a2412c870d03b61db4113875280830c4c1484039835e17da001cbb51266218c7e28bb5120e3fdc5c08bbb06be408c034820f09663d7c3c68df310ba171c6fd87030cd2002c1378065000629b441c83d107be0f8457f8af515fa3f546ef88e916262e1c5098f8712ca2df4736804100ae2e040018bb5177620e453683d1170e2df473680410f1a37cc42e85c71bf61c0c3348069041e2bfc6ef8a1312ca1e4c0058547133a09d44748afd15ea0f841ef8fc5120e0d7c81184b304de01940cd8499176239043cf888910fe2d9438b88a901b62eac0bc881b09ee00e419982a280733c2c51b8a6703c60c7c19082fb078e00e4056849b017613ea01cc4bb007600e408e8a4507161fd43bd811880af2ec4266888910fe2d9438b88a9175605e412c881b09ee081410580571e1605fc77a82731e96210c25c87f480af0ccc2fb40418f1a01a45dd83d114da019429b88a91761000e5c08bbb06be13545d888891756222c43f84c516ce227c5da890700d21e3413780650082109c0568b8716f2054c12c80a717022eec1af84d51762408c44f84c516ce010421380ad02a61c34408881b170e3e1c5bc8fd5162623a43c68df310ba171c6fd87030cd216a40058547155609d44448bab111621fc7e28bb5120e3fdc03484b31ebe09bc43980650332066c03f8f0b0aa6000c56c8a9106463f9c27c8ef510ee299c2ac82d90c7a1e3c1688f7f1ed6265c7a58a31012603dc0d64003962623a45d584d5120e0d7c0328af1156205b457a800311d22eac26a82270bd20fdc0af89e30a5a04f45228a3902422f1c27b8ac90445000e18681db0c6a000c07f857b148a057c434805704ba19d2053c205041a08cc056894907720ce419983a1071216bc47b84f7014e056426782c906c908ce24d84a107fe13ec11980a7071a133c31a80ed14722692164c16d01d9097617284f684470b9426741e39f0e3fdc1af88b107563bd46aa88431dfe3d2c392856082a72de45c38b1311d22ec44448bab1116)) (q (ReplayFast.packedGroup 6 0x12341034097970e025a0b2c1650a110d2647486fe86771a7457d40339f8a3d9c19082d1006622747e4856b0ef20c2c7ba8183140e05f4410879a86470c2c191433982fa060a132c1130d3a0992199cfc9006505fe2ac867b05b205fa191c183094605f205dc0bb12cd00ce7e283230df6128c0be818300660cbe2b5832508023f52195cfc906450c9e785855314de1112108cbb51dea0842192c78f0ad10c8e3c78fde86433db47c0431f9ed6157218cc4ff0a910c5e27f85468617408c25442fba04612d20bed02302f90bce05184e285bb04a43a08a1707390ade06187ba843f087c5dd42b580260b720b7c16f175d07ce0f98bb2854328fc5d9426b84d62ed2149caaf177509e62fe8bb4838b14740e2427387022ee212ac0cf0ca1080e1018bb2849f18c415a424b8dd22eba120c24f1765066615b8bb2832f08ac0cb41499232152a09bc3531759025e04b8b8117750436589873681eb012c12a4097812e04dc5d881e4814f2ed448380a7042d036e444862905f5025e04b8bb4814f0c3430d4097976204dc3a080a701b62eb43138097060a089414940979762036c0538bad16ca2e043a087d317560ee4256830f01ba1884313824d00c62ec4156816309ae0e5c4c287b70976025c047824b068e20d4054853b08f6124c1d340db8e822ec409b832f052502b65d88b650331029e77a82791e922e0481187411c8235ac2e384ff176213342a48bab01ba04dc2638f87015a3f1478584b311d209cc4ca836d06d6062c7af80db175a377c08986630b5215342a983690ab20b64736899d05463dac7bf82d10f1e03d44838d6b142637cc053810c81eb090477f872f1ea63d9c7bd83511f92134c7fb83d715d229943c3898502ee293206dc0f5148a241c0d58bb116ca31b43e9814901b6042443186050a32137c3dc4149920e2c4c57f814911d2062c0d58b65061a0c0c4f286710c0a1ee2139c2791e923c2c2598e411ad6171c27f8bb1099a152477a830b1bbe044c33185a90a9a154c1b482f3041e2e048118741026e131c7c380ad1f8a3d7c07a8559148a0b6425684d71cda0a8477a8f871f8a1754028802d1fee0a8c77f8f6b0e5e09ca150c99d145212f43e188cb07ae37cc7fb8a1312760a82139cf7f04e50c2e5d881370e820cbc14942f3826e2ec43a08bad065e0a4e053857300f103d6474890717622d945be8b790fa603d213fc46d0b461c8a13ccb7d16f21d045d887d31756037409b83ab06be27844fc87f1148a2d9447480f58c6a1fd43fe82f3058e25b44b7830d103603d443f879113da150a026ca4314c22ec43e98b65009904f65d68871120e09e444386171632184c324413784fe2e043a08bb9027a27843f280dd04a204dc5d588571762181c3fc427f976a2ec43a08bb906be0eac13f8b650fa62c4c06e8bab06322aec5218a5684ff191c1ce8a45014e0c2a09bc137176102b6056893317690996132899a84c327544494241841e2594736879e8407377c1308113110e080c6b541f38a8a284a09ec9e101c604f20f7cbb51dea0a4a0eeca130be637ca086c4590e0902b65d880ad092e2eaa056cbb1170e148c3e981f30a0a02b4189863b0e9600fc1b683d9175902b62918bb10fa607cc28280a701ba2d945da88d30372077405681f317621f4c2828523014e04345da886110fe218c2ca85e515c62de42348891156e09fa056c0db0c260b1c468890717621f4c5da82c711d20c5c4b18a45148228e458684f30159077607481f2815b2ed45d88515095e07bc2b887b3015a181419a410d83e6148c5d887d30a0a029c47480dd176a234c0868bb503722ec452d852310c2218c2ca85e50c16077407485f0821b0b1c0868bb10fa62d9430980db176a0b1c46888d30f4209043518a4114722c3455080ad160a28bc304410d863e2914279810c863f20ec18b83590e8e2b942ca42c797622d9406d8a8483e70b1c0f9424197622d9406d861304810b1e5c3852317720eac2a780dd06be191c053839f061502b65d887d30159084677f872f1ea5002627782c7001105be0b7821104010bee2c786ad03e90b265d88e41099a1ae2111ca550d7e1b120d6cfc520462eec7aa8f6d1efe0b443c782231f920d440d68f7a843315ec10c408381062b12026c88900990afe31987450eed0ad63a186f284ef237c4b5827685473bd45da8f0b09662842149ceff0e5d0a461a387b284ff222c1c6427582521ef44818bb483c71bb43e281e284e70b447a9878f1ece1594111426d962a0a4a12ec6b10b2e1aca119cd810d8e35fa118c30d1136085a111c52109a505ee4b18ab1154e05ec2c942218bc20d2210cc6c70441083672c81c11cad07ce5c08bba83c71f4410c41db92ca39b43cf41ad9ebe3d9a0cdcef512fe0ad4359419981b61464084418d84de0fea028c66300a22aaa0bfc2d1204624e20bcc74d1755054e3d084f2827b263407089e0826f1f4c3d44123962611a205dc7fd0619029e05d80a717622ed43e986310c5e030c001807903561c4c3dd87ff0cad02ee05d87d3176102ee0018873090d029e05d8629175609445dc835f176a241c5c0863300062ec43e98b650c26036c00583d109aa04ec20d88e916260c3409b8b1304a218cc3148bab00160f441af8b810276106c21384ef09aa12f426489070c6218bc0618bb10fa6000c032842d0cba) (q (ReplayFast.packedGroup 6 0x2ed41e6814302d62eec44b83d708da241c51a8b1300ae2ecc2618bb111d22ed4049892f0ae6214c4a080ba82d72ed40a18a3117662eb42bf8875120e0d1405e874515fe1f8c0588341075e05340a2859d02e205ac431839082870f345dd8bb910aa1754116822b06be0f5c28f8bab176a040c0a183b30e9e03942c082e915b60d841ec4143976a2eac1e68bb3175a21d42bf8bbb0a3e0f5c5dc835f04ce2d9c5d888550baa23a44838ae9170e2b6c05e89db116204a40f887c1028606542ce43fd9ebe07bc0198f87143a12fa1e6cb8117650b765da8bad0afe2072132cd6b175635542738e2d01be1b3c57b82dd04ca08344a6438d976206ac1c6807887532ec40fc87ab0e1e195a1d3c47108690afe5d68875057d0e863f7876b074100ce7e2831f05b23f5401943a19c5a1c243f78a0103c50e363d589e880673d4c01942af855e11cc1c3c3a910810cfe5da890f067d0c465da8bad15fe24043f142dd89ce38b406f86cf15ee0e8413242339c5a35ac0898e351c82392c5d88d5509ce037c3678bab151a1a7c11984a480cf38b46b581131c6a392c5d58d5500ce1fbc33980050b16220c25240e5977603940738985116d0b6e5da8345175a04dc3b0852106be1a2416e81350aa101ae5dd82db05da22da033c1131c6a355472587ef0ce60834188404f80d60494033804f047d040e0818a8f17650c8e06f831680673d9c0198a0d0645040e1c6838702062ebc1d383fd17662ec44438bbb079e11f42168313050a0d743f2822d079a11945d643fd97022eca1d3c387071a0ff41d344039faa3f1412e831f02fe0b6401943a797762ecc5d7835f10aa0f0c3f28b67162a0e9a1ffc3b909ee0e221fecb8117650fb63f2878486a73c044bf866d06a50e363d683ed17622ebc5d98887071a21d439c8bb50afe0e1c081847d17760f5c26b8bb906262bfc1fe836f06da0dac2328b65017223c4321860312b10ff651488b30e0d0fb65d98baf176227c41f4438d870e1eb40818bad071a2eec44b846d07ae0c4c39a884d0836099a1c6cbb317722ec42f183e8870f0e345d940339faa3dcc1c384c70d4200ca1c6cbb107da040c5d783fd07fe2e1c5d788870ea22c5438a8b650d1e100c5dd835f175e1d4426b87e5045a08ac36581470fd61a942fb8217071a0f7c17285ad11f2133c5d64403850a1f5a1ffcbab07fe0a143f285da87ff1f5c5d743fd97720ff45d78bb10bc62ed41f68bbb09ae0f441dd43fd97622ebc3eb43bb8ea217cc1dd43fb818604321fcca6d154d0fb65c08bb2851338b46aa809512be0a22081cbb3004f009c0818baf17620e7e2f18887176a28c42f98a5d0d0a1eac4cf8b7916fa1c3c1cf43c58372173c5d7888714b6194c53c42558ea22c642f9867e823b1b2c08e4103975e1d44013862d07da2ed45188baf0be6241c30b8bb1110e178c1e28bb5175e2c642f98bb101262eec28f83d709ae225c081843d07f22ec42f18baf110e2ed44838617163217cc3f2883715d22de45be8adb126222e42ff802904aa20a21fcc5411452104420c836b06da065c3b843c5975a21d41c583c50afe231c2ff814d105109564c7825487db18b45dd84d7004e2ebc58c8bb50be62ec42f1809307a20eee58c8b6511d2030c15283bb0e6d00667e2855905b23bd478587ef1dfe07bc78a835502fe0064417844887d32ebc46589ff018509564718254846708cc579438b87162ed20e7cbad07d2058c53b81cf07b3160c1fc42898e66035c14443c7976a234c5838392878b2ed44838baf0e7a1c2c34543bb887a1b521c5caff0725009e013838b176624cc5da438b87162ecc5dc8bb5175e17cc0138baf163a2eec28f8bb113e2221c34985bd050a1f943a88a7887172e045d94381893e0616441823303090c4624784a4804f2ecc1888bbb004e2ee45d78bb50be60d7c54787e51772139431b8451097a2d9c5368bb10f5623943f3424f8b32093a188cb81176506de174840c804f0c445dd8521036e2ecc1888bb9176a2ebc2728bbb06be009c3a88b190be62ec4443803717560e0407380e5021a1edc1c5438d84a221d41508bb080e321d41508bb0804f2eec12883d700e208b45d88887079a2eb41d985cd0086009c289848686232e045d941fd8e7a07f2120cb5f163a23a438a8311156506de1c6862d1776147c1c6862d17760f5c5dc81b70766225c5d9835f0786277c021822d175e2c6418e8bb1175e221c1eb875108ca2ba42088638836f2ebc5d6838d0c5a2eec1eb8bb517722ec45d9835f10ea1ce4443824b0786277c150824116ce175426e8a45163a1c540db81470c910e9e5d88baf110e1d4457481c6836f23a458e85910c2a06dc3d082c48743220c2c542899c5a14045798288873f00a432b438d97722ebc5da8bb30be61d444838b1909ca2ec43168887151e2eec1af8715070225e41c583d111510e2e13386d516ce106c0e3438193e2030a145cbb515fe26b44d8828a86f72eb443d813686cf089c3ba432385a222742ad877905b23f242b58fd91fe20c8a00ccfc502fe19ec22482d100321e9c199895f13160d9a19dc33b05550de67fb84a286eb266437a433985aa0ce21b9cbb5120e1aea19cc2fb06710d9e28085270ef10d4e33d8f5305a23d9c1a943558d62097425987b086a71de419940c18182141a1a8caff0da50cce7e28332840f) (ReplayFast.packedGroup 6 0x667a58d5509ce38b41918ef50032006c081800917662ee45d880531cda0aa406f8bbb176a0d7c483816902c618a45d8888907a2135c77a8a8f170e31b414989df1ebe2d9c3f28707045a290c06d8607157621d4080875709f200b43678aab1fee3bfc33684450d521ca404d87e907ea0fc420d86590daa0722029cbad17662ed44448053175a2ecc43a862917760f443a2870707de227a029cbb915fe017a00dcb81176500265d980090176014c5dd8103176a00645d8816907a2135c3a0801b15aa2b6436a843d17762d9420d871d04ce1c4c182821d00f1006e7e28bb3003600245c38f87098e3d7c6aa84e71c5a0c8c77a8bab0176014c5dd8103176a39b415480191c8209944ce8445011a377c0338eff0d521ca42ac82d918da2ec42f1820f07a2135c4838ff71ad60eec0868df301860a242ba857311ae066c30c89490aaa06b2046c01b17662ed4004805300322ec42f18bab01762eec0b183d109ae0e4c1748a35080e070c0dd83bb083e0232004c05317762ed45dc801907a2135c3a082930012106c36a4009975602ec0298bbb02062ecc00d8bb51cda00647208265133a3d2c5dc835f170e0f443a080090546227c3f284d717621cb41498c6d16f22df46aa84e71c5a0c8c77a82a9088a0da47af8163120e3fdc0728bbb07a22ed443a842f084e106c086840b14d229ac0e181bb0b3a0a8410040e5805a026c20d810d1ee63dd42678a9b140a08e407640bb8032014c5dd83d109ae2ed400d89071fee2ecc5d58ef51aaa139c716832301be2eb46ee82bf068a02f42bf88750e8a2bfc1558167026e1b3c2a68bb11c8208cc2228e6d00ce3bfc35487291ebe02ec0728a310362029c121833f029a17fc2ce8863076d03965dd8ef517723d2c1af866d151e026a05dca9909f20eb4174830881372eec1e8889f045a16c41498fc51f0e0c7c16c84d70cf60b4420d833311321de40728f670fd60842046c41504010026157816909ca058c004835d07fe13dc35283150c4208b404d8485074a02341d384ea80a72e045d9401b8032040c05d8141176a2eb42bf8bb3003628c443a804501762eec26b8019079e2eac0818907068a02f41c5874515fe0c440b380b105d2231c11383af029a0514318859d080a101c2108829076e11540298215031905065dd8099079e147c2f8827f06360c741b6804281772e045d9401b8032040c5dc80bb1776050c0818bb300322ee45da80bb079e2eec1af809909ca2eac5d6857f10ea215428f822d0baa04ec3a28aff017214340b38141043e0394048801b0322241c3e087cf026a0ba410b83ad06cd050e42a851f0baa17c20a0c5af082e226205dcb81176501c63148889054d006600c8bbb17022eca00ccbb111d200645218103176a01c45d9862903ca181c06d8b651772278c589890716fa02ec0a08a6d12f22a240348afd15ea07ac0f086af042e0fdc0a78adc828335542738e2d06463bd4081801900e22ed45d988e90dfe0dbc0f28bb914862d9430389e31626036c05d8e6d05523fdc2558f4b1ebe135c7ea8fc501be1d045b28607111218a425e87e512222aec2dc879510ea040427c815d1f0e00b43678aab072a07ea05dcb650c0e222431487bf10aa1c343f289110b7221d40ae8bad00ae1922038cb81176500663a08bb11ebe02ec0818bb517560f345d98071170e3e1c26388e91aaa139c71683231dea050c73682a901be2c4c483816b14da25e457f8ddf05561b3c4ce84451c6a28c41078ff71ad63f545b28093119601a42ba81490ae637cc0a080950886085c25387090ffa3bfc72089590d521ca400c416b8e820f345d980711776050c26b816b06de2ec44748bb51462241c5898b650126062c2ba81490282085c49786d50c96133a0b5cf5f0176040c5da8bab079a2ecc0388b871f0e131c4748a311aaa139c71683231dea2eec0a18e6d0552083c4838b131fee135c6b58fd5097a099c5d88e4116ce024c13285f30aea05243ad8573133a37cc0a0816b088a0cec2218ddf005a38d41448eff1c96235c35487290032100c4ac87fd072901c63a08f4b176601c45368b871f0e3d7c6aa84e71c5a0c8c77a8bab079a040c0a18e6d0552037c5da80bb1626241c5d9897915fe377c15586cf133a11141b4820f1fee35ac5d88e411196019c6f98eff0cda0a2446b803280e30f345dd8bb906be3d2c6aa84e71c5a0c8c77a8bab020639b41548bb50176241c5898ff7176635ac7ea8fc5113e16c43f2822d17623904132899d088a0da47af8b8716fa2de463681711f0e1a94151803303de00b42bf887515fe09ac39b8a6b14d2167403887071be621fc19d85c11c6a05fc7258381074105c67af8f4b1aaa139c71683231dea2eac1e68bbb0206050c73682a917723904132899d088a0da41af826716ce2ec42d8889f11d2083c05d8ff7176a2ecc26b8d6b170e31b47c388b1025205ac6ef802d1dfe19b4019872f12fe17dc14480011be60f244f8899e82d72ed44838b130afe21d457f87c10e6e0ba45358a69099e167449780b082872ed405d890716263fdc5d583cd17662eec77a8d5509ce38b419180df175a377415f80bd0afe21d43a28aff0556043429088390d9e29ac534854d0b3a02c4518812917723d2c44f835f045608b4555826711623904736844516ce1a940338369054623a41fe40bb8206)))) (q (q (ReplayFast.packedGroup 6 0x8b4115800910ea1d142f3827505d204fc0ce85bb0396070c2c084d104020b7c2158a950c9d04fe5da890715f20b74056859c822f2eac314807081b7019c0878009176608ac2ea811717622d945da88e9028623a45d88b65175e120c28f8bb506be10b409f83b907fe22041f582e101b62ed41dc888110ea2c1c1a5814081b72eb40ce8af914b6050406d88a882872ee451885e311a606e457c88a10e3207e42de88bc82830bbc45f413f97622d9403387e500e1045e0878067175e2ecc004851f0baa045c5d6846d0b75047e1ff82e507cd01c65da890715f22ec45d580711112181c521891115760fc409f41178a3e17545d8822b10ea0f1c3a28bb9085a1c1c4448bab07fe0b941f3410f97662e045dd410b96262a22077cb811775019e0338bbb17022eca056cbad0dce0d12035cb811775019e035806717662ed405685211702227c5dc8a3302aa2ec2056c06b14da0f445d8870d1151023e0e4814a80d72ecc5c08bb500ce2ecc0358855177228cc51885ef07ae21cc2908bb1015a221c0a785910af6043c3358867023e023a056cbb1176a2ecc033806b10aa2ee45198a310bde0f5c4398521175e21f4056806b10aa019c5d88baf176a14845d983d7177221f43e9886301de2ecc03588551762218c0a440ef80162bb405140ad8f06043c452815d02a2051448380ad00d605045d940ad80162d944748b130faa258c17c8925136d023e38a8b1d0f3901ae5d98c6d1702019c2908bb5022e019c5d884cd1aaa139c720831917662e1c7c38c6d17023fdc43985211dea2ed4736856d05522eac0cd889f09aa0d7c53683d107be0f842288fd509ee2d9c48380ad176a066c1af852100ce2ec42b68bab17662e0444f83e107be13dc48384d508a22d9c1e88a6d0fa631b443181910016028c085808f00ce14845d98b810336227c1e88c6d17621f4c1af84d508a22d9c53688630322002c10786130c622ed42b68907099a35542738e4106323bd473682a9170e2df45bc8ff709f2085c3e7826d1bbe080c6f9866303e616a44b2899d0f3e111477f86a90e52067c7a5866d034e2ec43e9835f09aa11445b38613113e0f441ca8bb517560f841ef84f7120e3f547c3865d062a03bc0a18bb1176a1dcc138806a82873f147af817e81df227c1f08bab07be13dc1af84d508a22d9c30983d1072a3f545368f8701de2ed457c83db119e2a2c3ff806a81df3f147af817e815b269c523826f175e37cc1078003067605ec2b986630772042c03185a9015a267406b80ef0f9e067c7af844509f20e546ef8f4b03e60da44b2879f0cda05fc7e289771625045e5d68aff008a2ee444f8838808b2ed45d6857f10e628c451980450299028e58982c711d2258a047cbb50af62ecc636806717621f4c1af8521170213542288b67113e0f445368863032218c45d583e107be13dc4838b7d16f22e1c1dc865d0fd6018c3108315011e13542288b67176201e425b8142811f045c051808f068e1d242dc8713105a09c42ce848909b208f4473819515ea1da44f24117976a15ec4398117103219ac26c86c715ea0a4409241a7962608c2035c9d300d5067e4708bb5035601e42e8871315aa077c554419b976a2ecc0338bb9146628c42f78f49176213346aa84e71c820c6477a8e6d05522e1c7c38b7d16f231b45c08ff710e614840cd8bb51766019c5dc8a3317621f4c431862f16ca06ac03c82b70e261ffc29f419b948e177427a810f175e37cc6ef82030652083c0f9866307a625942d48fc505921e7c222866d06d2066c7ea82231ebe05fa0cdcbb917622ed41e8815d028a20c45b287d500f105265da8067177228c42f78bb30fa62df45bc88730a420f440cf836f0336034c2bd88190cd61b0c0a48af50e61067e5d98b810a4218da0a4cbb9052a05220cdcbb90bde28c440f815d0c4617b417b814505fe0bf20aecbb9060628c42f785f9042e05740d9417b87a2241c41c8b1311d205ea0c8cbaf162a071a0a5c14b0bb2085a0c6c1d3037e0d3a0b8cbb10bfe20c43d24121877e04820b5cb650e2a221c415414f97720c0c0a782f9036614c40aec4e91145055622e8078828321545dc85e300ce2ed451981410299053e5dc85ef1462207c5d884590a62178c0d388c7133d05365da8bad0afe0a0457f833f03f10526496851a828713541bb843682432ed45d6857f0f9e0d42056cbab17621f4c09080ad1026086410b40678a42019a09bc44312fa130208dc589115503964e5832081373d7c18f40678012019c5d98bb101ca2ee45da8af911a622844838a310bc629740fc86e3027e26dc04d836f13221f82072c067050a2e045d9409b977227d404d406796262ed40048af917662ec409b8bb301ca2ec40048b1307e623a45b282ef13ae019c5da893314b622a412c81971702048c01385f508be115c1f58bb116ca23a45da8933033a2c4c4838af909ee0d8416288bf0c6a2df41ac85ff12da01944f1811b02ba053c0aa872110ca229209bcbb90207234c080c8a1012503965d8800917662ed4499806700ae2ecc3eb8bae81b7096411384248177070436b40679766019c0048bb51265019e0048bb517662eb41a286e7033e2ee40338854813717ac230408d9faa0d6c37b406797022eca02fc46b070d014e1898734803718a4488401995fe0432004c009176600645da84ab0719) (q (ReplayFast.packedGroup 6 0x3b201cc00b07d100c65bb80250481008e5da8907176a00e45d6857f175e008c0188bb3004e002c01e83d709aa2ec45b2803311d20d7c03387e516260d1405e80a308761a8c1ac8167061a09bc5d58479148a089c2f485ff154a096401d845b08a60d9420282e708c6020a01dc027176621cc5da8881067900e65d7802300622ecc013800b007a00cc5da80671626241c02686a317561f94163826f176211e45d7800b16ca15cc01d846d07ae2ec45b288e9044e17fc55282590072057c574810a80770c3403489cd021100c65d9802700162ed44398119007a00cc4748bb3176a0d7c5d8802700ce2c4c483882706b21c343898a45047617543f9888115f2048c0588a7f039d008e5da8907176a019c0138033176600f41af89e707ae13241e1842f09de106c02b802309aa1f945da8bad0afe2ebc23f887316260d1405e874515fe01340b3837b02ca2eac1b282c7061a1154137822702de00c43ba4023975e11fc1eb846d0be206745898023120e0d9418d804d02b22eac13f84f7040200ec2d381bd00be0bac1da807e80af2ecc5da8baf004e15bc2f8803d0baa019a01ec0ef176500e65d7820b086500ce0198027007201145d940398072148401c8067007a0c541878984807b2ecc01e8751004e2ec42b68bab10e6019c3f288870e76291c5c383b9007219744478bb5006628c401385ef103e2ecc3a88bab10e6019c3f28bb1110e1cec22c83b9162a26a438a816b0e020d1c2bd81ff024900f601c8067007a0c3c18a8984807b2ecc0138bb1176a00cc2f18a3300d62ecc01e86331f0e2ed4013865d07a63f1401984c71cda3bd47208d5509ce2ec426683190552019c01c8baf1be60cec02884451e920da47af855905b222cc1b5836d0932015c7fb856d1756018c1078d6b0bc62e045198207035605543dc81391bbe00b4248835280d701e406189da807b2ed4033802700662ecc5198039176221cc2ee85ef11aa2ed45d780570bc606ac061825b021a05b4580403988962eca019c033151e2eca019c03d00722ecc0198751004e21cc5dc80670fca2ec44438b870e760ee41c48315061e261201ecbb317022eea01ccbb300661d44013887300ce1f943158baa806700cc5da802717662eb43a2837b15fe15fc05e8281177202dc1af887300ce1f945d8803917560ee401e82510c5e10fc48382f5026a1f3c0f482170bd22de45be88630cd6184c35e86bf030100f60138bb5176600cc3268baf00ce02dc5dc8bad176200e45d583b90e8a02f41af88730fca121c00182db0ae6039c01e830f130900f65da8aff0afe009c439888100ea243c04740398ada009a019cbb3177202dc03380330cba0c541878984806702dc0338033062a0c3c4c2403380d62ecc5bc80b7020200e45da8027175e002c2b9803d17022ec443980670fca121c4458fc51faa3d2c6aa84e71be60cec33183171dea39b415487ed155611141b4856d1ad639041dc820f17720d7c3268f871fee0e24073898500023d7c03a8ddf005a3bfc336803311ae02342484075804e21cc5da857f04421ee201ecbb3177202dc033803d0cba0c541878984807b00e40138bb1176604041dc80b70c9a21cc5dc80670fca121c5bc803d15722c4a01ec88b004e296c5da835f00ce0e24440803d01ce2c243db810b11d616bc4c2403980ce02dc0138bb10ada2ecc0808bb90c9a01d41ae8039134e197418a898480730d745d7806306be09bc0568077007101d60138bb10ada2ecc0808bb9016e1934033807504de269c32e8315061e261203acbaf091a018c3f281a500ea06bc1ff801501b504060138bab0ada2ec205bcbb317022eea056cbaf1756018c1378385004619e2046cd81030a088c0bf4071804a0a92035c06b0a3e01ac5dc8071176610b45da8bad0afe009c43982bf017a2bfc576835f06262ec4047856d150101c65d9806b1772147c216807100ae2eba038c027176621cc03387e5090e221c5d8406b80d62eca013cbb3170e009c5dc8bb117660234004839e804f043c046852117620024349808d00ce1f940878bb117661d445da83d118260d7c3968009120e2df45bc8af90202043c04680670fca2ecc1af800900e208b411585d51162009c1af807117620f442fb82e5016d009e0138757176a241c57c8bad017a02b4058410184aa11d430287a5005229d445c408d976600245da808d126501c65d5862900e1036e352865d023e01c65da8af917622eac03888890c0e290c0cc891116c62d6427e88790cb20fc4178408d97622ecc004813f011a2ee45da88d315f22c4c080408d821e0d7c06d813f11d2019c5d88b6500120d6c7ea8ef5175e35542738df3067638b406f86cf15563c2c43b83231cda0aa42228bb50966299c28f85d51c8238d47258f8717661f9457c89070246296c589811705de2e044ed88b10252049c13c87ef09f207bc1aa809b0282083c0588ddf012a257c28085551eaa039416882d30ace02340818f4a811b0d6c7ea851f1f0e046c1608fef067202347e582c31ebe16120a0cbb5175a0d1453e87c0816304a45da857f10ea09d42ce80b0827f2ebc033810f0a3e08b4115800902822ebc033810f045608b428f8bb30fca00245d88c1307c60d7c39681170baa22c409f8757175905065dc83c70eae2eb209fc129176a241c1af8baf08fe0f8c28f80670baa) (ReplayFast.packedGroup 6 0x244c3ad81671772089407981ab009a05ac0b7825907c217120b7c0d316ca181c156815e82d72ee43558bac82cf161c10b8167042e1c34156815e82cf2eb42bb8aff10b202e20b2c2170e1a056c26b8175012a14e20afc087048e0254552404d975e013438a8b150bbe1eaa056c2251766021c0d583070f5602b4488414d83562ecc30380f31112089448880ad060e216c12d858702b6135c0ba80950b7102b6158860705e61e02026c889175e168438a8b150ea2294429a868f03f2061c1ea40458ace0114026814d015905760ae836b000608ac2eb415d8c222eca0accaeb17650556115830482a70dbc167415196ca0cb20a7cdf3175e021c7168286829b04840be41278242049a05ec1210179015e0908056808b0484022406f824201ba0a5c121052505260908396828b04843e641438242249a021c12100850506090889e827f04843e5413d824216d209dc12104cd04e609083c2826b04842a0412d82421312060c121097902d627d80c10169049e5dd851f03ca0d245dc836f0bea003c20e40bd817a2eea091c955023d04865c08bb2804f009c126891f074e009c48f8bc4823f3d7c263894a81b303642cf411b85ca09ca08ccbad0092073208bc0db02d207da04fc09f06f90456043809901b61d5a087ca45147a12b2085c4d707ae18045d681a10069004607082ec801f003c008831d026100d60018bad055a00d202ac055175504265c38bb28207135c3968bb080ab04b402a41018a3e28ac04b8bb881ff068c071872a81fb11b40b183a30d69027e04f8272818b1f9406240d79756181c1c787ab07c902ee30c81530a1d02ae5d880d1015501865d88b65066a0182051cbab1762181c2268060812f0f5c18985171765025605d8bb081171a2c06b8baf107a085c56b81fc80171e5c1818baf11d21c540c583cb0116002c51c8a41012902065d881f90f5618143668bb90606181450d811509d2028c16540238d9e008a03dc08100f608fa043c09700050216042808680ef044c5d78df109da01da077c0df0d9e2bdc38f8afa81db2ee417285a4810f021c11f40e7841a280434540e5975a11b427840db89ae0d5a052c897014a1d3a04bc097176503161508bb0817b0f5c4ef4057913a015a05bc9f103720f0202fcb871765015e02b86d900bd02c65d78b1914ba0a3a02fc05f02fa02b63e4818281472ee418186650a49026e23881d8812b2ed449882170d1628bc012409397721f4c58e871516ca23a44d48657058e05c430a882d10660d344158931147229044ec8abf125a1204166400b92b2002a047c421123902265d6857d0f4619140444077942601da01ac46d02c600d435a408981122eb2046c04b122902262be808881172ebc4428412810700ac146403b9e1628dc01d407f80d219a201bcbaf0ea200da03bc86d00eb1b74339403b9e1600ec01e8a6f0ddd01c63aa80fe8073131c01c406f9f8a019e195832f008a060c0be804d00ce10047ea86d880bf3fac02f406b970e2eca006c00d056901a610d85c701f9019e7f8837880bf3fc416a40579fde0bea026cfef06f101167fb830a8083299c18f403d94ce156201dc5570ab100e62ab855a8067262c7aa403186c6140a004c08b0011009e24581c48047267410983268017255c0624003976a241c013800307a62ecc5d88bb90bc628cc01e80670fca008c5b28b1300f206ac06180930e2e1c4c15b89790e3a059c0b6800a8047009c5d98003177201145da83d31762178c519803d00ce1f941eb846d16ca2c4c03c81ab0186024c38982b70e3a059c005c43d08120104205400397662a3c0198bb5120e2ec45d9802700ce1f9400184590be6221c30b88e916ca27c424a82c716fa05ac1a680c316f220b451c8070800700cc5da8023120e3fdc5d9803d06be009c5d884cd1aaa139c720831910e6019c3f28ef5175e37cc19d86630fda01442a6844500162eb46ee856f057e0d1402280bd0afe1d1457f80951f0e09ac41c84d50e5a00e401d88310bfe184c552887f1116000c0188b7900320fdc5e38a91101214ba01dc4d5176a20e4262857f09663bd4785887714ce0c340b280ed09b204a403781e31016076c7af8eff03de106c201403997022eca005c02717622ebc033803d00662ed4011890717661f9401c803b0016000c2b9804d11d22d94589810908ba015a026cbb300462ed40138baf00ce00cc01e8ff71aaa139c5d884cd1be60cec0288ef51c820c6433187ed0a9a111401c803b0016000c2b988891ad63f1410784b31e1621dc5338907009a3e1c5b28b130d4625c44b58479061a13e424785ff093e1f540ed80791dfe07bc7a5825d1ea6026c07282d905a20ccc3bc8f5f1ecd015e35183590c0a27640fc80c3109208d2026cb871765002e26a8baf176a241c1af87e5058e028c00583d10276106c26786d501d900ee5c08bb280732ed40118933176500c6483896f16161a8a011cbb3176a00cc01e851f0046009c0338031120e2ec43f2851f07ae0d7c26a872d02e221cc5d88887175a1ce439d8bb5024204f2018cbb5120e2ecc5d88bb5006600f428f8023110e009c03387e511d22c744f882c712c600e40138bb500662ecc01e851f004626a45d8888700ce1f9416388e9069a274422c8b1d0c2a05ac13b835f0be627c45b28495105a290451c846d00620f0c20d884715b6))) (q (ReplayFast.packedGroup 6 0x6c33380b2800f3c2c00180871dea011c26b83d10f92030401686ef027613bc0b38bad02c60ab42d584711c5a377c14b80df062e39b41548bb50966154c0208bb3098e3d7c5c38f8702b204547e28bab1ad60374013812f123e044c10482bd0c1e01440038877007608dc14f82d9020e19ec1d582d11e9202b2025c6270d4a017418284ad17560304459863f0cbe0042024c0030092023c4c0404795d62eca020cbad1766005c08a8aea807f000c0b686d502321082015c087176600ac5d7845880572ed4483802b1766021c5d78bb51762221c049402b976600ac5754037807a0104263810480572ed40438baf06e22eac3e48087175e2ed401f8bb0802f000c5dc87c9006e005c0158b87176500ae4f0835f01c2038c3db80ed0085005e00b8b871765005e5dc803709aa1f2400b8bad00060eac5d9835f0e8a2df45bc8bb515fe241c41c810d018204b45d887e516ce0284139815d01da010c1be82e90bae0874184839d0186291447486350c0a278c014853d0e1a00aa01bcaeb176500c658982ba805f221c1d440178f922ec40188bb909aa0d7c00183ab006e2eac06e804b000600dc5d580dd00622ee426a815906be2ecc1d58bb5007e0dfc06d80a1055a005c0b180ed03ee094c16b8047020e03645c3808510d222c454e802f0135012e5d7808706fe036c05082ad002e058c076849903ee1d9c11f804700b201cc08380d90b4e01ec0358205022221a201fcbb3110e2c6400180dd09aa0d7c02f87d310d22784522803f14da0f44465403f8e5a18343098844806f2ecc01b8031177213541af8003010e036c37c80a1055a005c0b180ed09321f943b3823f130a01cc02385a700360d0c0e8403195d62eca00bcbb90142136c1af83ab013d004e5d7875113f500462d987068013021c0018109002e2eb400880dd14ca002400980db100900260018109002e2eb40088a6501ea06740048155060a1e2404c8156801300240018109002e2eb40088a6501ea03a45dc40098022147c00181090c76005c5dc8bb5175a299407a8009095a29144748bb116ca1ff441d85bd0c161c4c58980310eb1004600b8bad02122eac01f831b063a1754090804b0006021c156851f0756136c0098145011a0044122813d0f5e175c054839d015e02d2025cbb903ca2ec201fcbab000600fc1d58bb90f6900fe474804b0a3e000c0848bab007e04842568a4517660e64070825101d6107409d8b671762079409381790fca304c55d808306f9012e00b8bad00060674072403f802e2eac5d68bb50006189c2db80650875005e5d88bb307ae147c00b8141177202f41b5836d176a00240018109024e2eac03c82250fbe1604025803e80f30f5c28f801702822ee45da8bb3001201e200bc51f0baa2ed400b8aff0006042411580c7045a2ec400484c30fca2ecc0f28bab060a29941b585810096054c01f88e90316241c3a28373060e1864302896b061a0f7442b80b8807f2bfc474815303162ecc39f8907024603340618695014d005e1168003021208ac5d8851f0baa031c0f28bab01ba2ed45d9803f0fca23a4004810f116220ec3fe83b1002e2ed4001851f02122ec411585d5018e23a408787fd10762ecc01f87e50012000407381f8802f02440fb8b1315fe005c0fc80e781862c4c1b9861f0c91031e0018bb907560d7c08d8130801b147c001800d011b147c001835f09b6003c09f401791ca0d040468358801300245da40159ad60772004c0091212031c5d5821d0212147c1eb8015001224240638bab043a000c084851f010e036c5898af914b6039c00b836b01da2c0c46989ef01ee04a2073c19d07ae26140fb817702ad00565d68577160e039c001801506d603b4469812881cf010c4c2884f060a242c04cca5b02ed002604380c71756040478583d71f8a24247168d6b0b8e037c00180dd043a04247c38e6d0a3e02641eb808709ae087400182ad033a11b406d816301fa1d3c3cc82e901ea2bfc2bb812902aa002453d4099975a377457f857702261b3c011899d01ce2bfc78583d71f8a04247c38e6d010e38b41af8153109e05541828bb91e923d7c485817701320dcc30c82a311d2131c2618299176239047ea89c312d619ec0c582d90c3a110c16885670fde015a073c15d017a010c09d822d0baa2ec472080ed02522014581861d06e63d7c1748c771e92291447484c705321f1c07382a30ffa0b6414187ef0cf60e542b382d100ad04a628f815d0a16168c09488b081eb000c04382ad02c60674236879909ae0f5c07e80db0566147c085803503aa0c14581809d05ae0ed2063c0cb018e03245d98003176a1df45d6819d01ea0392090c15306922ec2009c01306be136c28f822b027d02ee00180bb1769025e28f8096822b000c28f811480cf0484033416f94460e6a013c0270005002e346800a81af035c5d84117810e045a080c101000502ae06480aa8037006c5d940118022000a07fc31d01fd05ae5158002811302245da416787a20484264415d87c204842d84159849a000a0a6c36f059d022e0a98bb30496022c2ff89f516ca286a091c96b0c3102b6091806e80af3f145da8ef509661bbc4aa811f00ae0dcc1ca404d809a0dac0ac404d809a0d7c3088bb2809b05645da8153000603745d58607177203cc5b28bb30bae08940ae82510356013404380ad029a) (q (ReplayFast.packedGroup 6 0x191a000c01d1772131c7a48f5f001237c45d881e51ad601fc0158e2d1cda086c0118299000a39042e380ef133a000c5d580dd163a23a45b28bb313e21c5478588870a3e2ed44d782a3005a3e1c33d8fc505720b441eb84d70032174c13e868d0b32008400485d300ca2ed400e8bb90056000c000898f1206002c5d682ad01b603fc08581f680431eac3658147023a0c341818395119a14ac4778325112e2eb46ee807700ae3f5454986830c921b543af8a450175006626b83d71766000c39c81a90b9e2eb427080350002261400c401f97662ec444387e5018a051c3b18765143e208a002c005176600245d7801f07ae00745dc80a5175a1ce44748b1d098600845d888870e2a09ec08e818b131e194a010c02100122ebc06a80d30b2200945da402189ae007c1eb80fd00122ebc5d9875100422ecc5d78bb1110e2c5412f401b84a22fc400d4021975a00245d7851f00060c4c5da89af003a166c4a98bb91756037419b83b902de022c5d8401f976200245d7869307c62ecc443801d17722ed446989af0a3e000c52e80b1005211b400f8bb3001200745dc80271769007e00f8337109a014a00fc46d000600245d78b1917661d4448383e3003a2ee4010801f0a3e00ac30b80db081e0b8c3c38225032e08ac0b985cb0b320202016cbaf163a27c41e24029803a2ee40048bb3176a2eb4013cbaf140602da00ec01d1766001c5da401d935e147c1af80030756003c00e88b106360f5c0a1401d9756147c1af8003001e04f45b38009175e2c745d9833117621c5412b83c1000223940a1814507f1006604e86c8802f08fc6098248800f005c0d58017000e178c5d840078f92001a00acbb103f21eac258400795d62e1c00a8baf010e00b46b58bab0006096c01480dd07720064016825b000d00660ae8149095a29b435280db175a0062003c017170e2bac2638f5f06d60db400a8baf010e135c0018bab01ba35ac01489e11e923bd403183b91cda3e1c483893311d2001c57f801906e6030c10e857703ee261430c815b02ea25244a185c910ca218c00e883916ce04d200ec017029a27ac18181d6800f053c5d780871c5a37cc6b580690d9e2674109844505323f1416c84d700062eb46ef8007041e0ab40b1849914263f54027801d10da01d44ba802680532e1c7368015029e2ebc0438e2d1be601a4367899d1f0e005c7858023126612cc7e2802915d600545d780871266135c7e284b3120e053c7168b871cda008c78586cf133a3e1c5bc8b7d002e2bfc00c8839018608742bb8ef506e6186443b896b12de00bc7858ef510ee135c7368e2d002e000c1af830502aa3d7c7a4815b02ea131c01e82a3012a0b6433d8e5905a2019c08f89550dde1fbc30e8e40805f04ec0218bb11c822d9c09b861d0fde1bbc14f803905b23e1c00b80031ebe131c474867b05a2019c08f89551e920eac43480a105160b94522838313ee27aa014cbad1bbe083c5098ef510da01d443b86ef053e00e416c8015175e001c7ea8087175a083c7e284b31cda3e1c7168bb11c82257c00b8f5f098e19ec1688067113a047c02280331fca3f9c0148554805b00b40648060805b2bac12d8015175e005c00183070ff6216c10e858709ae00bc0a6836d060a05543db815b026a2d9c0188aeb002a2ebc0438017060e0874017815509ae0db43db813516ce0c140a68003005a216c3fd825b0b0e2bfc3ae85770d221a6434b818d0db605945d84031975a0ab42e18bb104b2181c079815e805f005c18385fb170e00b41dc800315d600545d7808702ba12b435280db175a1df2016c85b04b62ec407d4027877a011200ac015176100964838704802b00544258bb2803709a42bc804d095900565d9802d13e21f2400d8e6d004e377c14b801703ca35ac0898663004a021c71686cf133a084c5d6820f1756131c7af8bb31f0e1c5458a80031f8a001c7ea88cb154639045da8ef5018618742598015088a166403a895f13de1a9c4fc80371e920b64336867b05a201bc44e811f008a01c40148fe4805b2ecc4998bb480531dfc28040259766005c0f28bb5110e1d443478017162a1c5429a8b6513fe27c4061871d03120c0c0f3801300ca000c5d580dd16fa241c0d5865300222de405f8147023a07b40c78029068e00942408a39045e16fc09983b90249009e01389071769009e5d987510e2a2c5400b8031004e034406780cb14d210c40b684d716ca26ac38e82f9046a0f4421e81b6804f2ecc1278b1517661d440138af1018627c2013c16d15b2009c1278bb2804f2ecc3d584d70e2a2c545b288a90e3a0f4421e89f1053607e200dcb87176500460178bb0800f01045d6804707a22ecc04384d7098e3d7c5c38f8718da1f247208bb1022a000c06d81691dea38b46ef829701be0c5c73682a9176a0ab40b18fc51462012c78584b3120e154c008876b013a01b457b823f005a267403986ef10ee00ec14f82d90cf60b44037811f12aa3d241d5835f02960e0c20d81e505d21b544c0800680232eb45d9804709ae0f445d88c6d176a01042f18115007e004410e83fa80232eb4043804709ae0f440018bb5007e01045188bb302d2036c5d887c9170e31b402589070092045c18280c102061f9400d8bb51462135c0b180030c82197c32d80110c32142c5d5897305d201f4211401b800e222431486e103ea) (ReplayFast.packedGroup 4 0x17662bac0008bb3000e2ed2000c001175e0022000cbb116ca00340058bb31762221c28f87510e2a2ed40098bad00062ec400681e500022e1c5d9400380322884511827d003e02f2000c00d0a3e2ed40008313176201345d583b902de054c0098bad15fe2ecc4f88751001e221c002800304c2007410e8011001a06ac5da4011802200541a3805500b60a7407c812b01e208a40b0801b002d00760068bb500160c1411281ab176627c45d883c080272ed45d989f1001a002c5d88003135e06ac009806501fe006418282250781006600080030032127200dcbb10fa602240b8892080332ecc0558bb10c0e0004189851f0ea200340058887000623ec3fa80190a3e1f9405e40198032000400189af066d006622682f901ae0f940c981b50b1a098c312865506021422007c00d00020c4c5d98bb1110e147c001835f02d62eac30388fb089a003c1af851f16ce04e2007c0ab05f2054406b400d8a3e2ee41af800d16ce04e2006cbb900020c4c1af80030a3e05ac5d588fb17622ecc38a800d06ea028a005c00106262ec428f8bb30006002c04b800080172ee41af816b1756181c47d800b0f1600345b28375014500361af851f1766000c007800d027a2d9c1f6400b9766221c001844f0036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800088000808000000000002000000000000020084010000460000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800088000808000000000002000000000000020084010000460000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800088000808000000000002000000000000020084010000460000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 54, 58, 76, 86, 91, 101, 157, 207, 215, 231, 235, 251] 0x800088000808000000000002000000000000020084010000460000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
