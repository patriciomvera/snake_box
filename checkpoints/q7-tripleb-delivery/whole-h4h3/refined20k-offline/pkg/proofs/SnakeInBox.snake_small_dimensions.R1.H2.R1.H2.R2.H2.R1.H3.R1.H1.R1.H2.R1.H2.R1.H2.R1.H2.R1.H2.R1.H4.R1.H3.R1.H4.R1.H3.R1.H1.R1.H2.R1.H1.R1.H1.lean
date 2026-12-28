import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x14267d284)) (leaf 0x16e2bc538a3)) (.fork (leaf 0x1ae1642b817) (leaf 0x1fa3d46a8b5))) (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1da374688cd)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x12681c)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x15687c)) (leaf 0x16e2cc4b837)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x107145) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x16e2644b893) (leaf 0x10e615428))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x15b6af292)) (leaf 0x15e29c4782f)) (.fork (leaf 0xc217c2d81f) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1ba35462855)) (.fork (leaf 0x19224444809) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023045e8b1)) (.fork (leaf 0xe21b42682d) (leaf 0x11e80c))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x129e4c276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x14ce92522)) (leaf 0x17a2b45582d)) (.fork (leaf 0x1b617c2e85b) (leaf 0x2023e478881))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1a233c66851)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1d21e434867) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1b627c4d893) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1696cb594)) (leaf 0x1762d459833)) (.fork (leaf 0xe619431823) (leaf 0xda19426845))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1b235c6a899)) (.fork (leaf 0x19e2bc4788b) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1151c7)) (.fork (leaf 0x1021c437851) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1822844f899) (leaf 0x1376674cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 41 6 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 48 7 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(prev h 44 6 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(prev h 52 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x147e88288)) (leaf 0x1d62bc568ab)) (.fork (leaf 0xb215c2a849) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1a233c6384f)) (.fork (leaf 0xee19c2b837) (leaf 0xe35bf37c)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x63e)) (leaf 0x1722dc54839)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1c23746a89d)) (.fork (leaf 0x1722844c889) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x161ebc296)) (leaf 0x1822c4578a9)) (.fork (leaf 0x1021842f85d) (leaf 0xda19416825))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1b235c63897)) (.fork (leaf 0x19a2744888d) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1aa334648c5)) (.fork (leaf 0xde1ac3382f) (leaf 0x120810))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1f63bc7586b)) (.fork (leaf 0x17e27c4d81f) (leaf 0x13e84c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x153ea028e)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0xba16c2a81d) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021fc3783f) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1d61bc3584b) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ea394718c5)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1528f4)) (leaf 0x1ea2d452895)) (.fork (leaf 0xea1a432825) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1be36c698cb)) (.fork (leaf 0x16625c49883) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b6334658c3)) (.fork (leaf 0xe618c29833) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1da3345686d)) (.fork (leaf 0x1c629c51883) (leaf 0x141852)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 43 3 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(finish h)⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 50 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(inc h 46 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x145683286)) (leaf 0x1d22a452889)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x112a23))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1da3344684d)) (.fork (leaf 0xfe1dc39857) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x18ff1862e)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xde1a433827) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x16e27c4b817) (leaf 0x11161b268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x15e6b5568)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0xbe16c2781f) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c634c61883)) (.fork (leaf 0x10c16d) (leaf 0x11f80e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1d239454869)) (.fork (leaf 0x1be2844f897) (leaf 0x12de54278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x14fe9828c)) (leaf 0x1da2b45282d)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x5b036))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1a233c48851)) (.fork (leaf 0x102a03) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x17a2d45689d)) (.fork (leaf 0x1d21a432829) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1422744d895) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x150870)) (leaf 0x17a2d459895)) (.fork (leaf 0xe61ac31823) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f23646a899)) (.fork (leaf 0x16224446889) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1b234464889)) (.fork (leaf 0xf61d439863) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x14227448821) (leaf 0x13a66d280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 42 5 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(conC h 8 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(prev h 63 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(prev h 49 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(bitC h 53 0 5 (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 45 5 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x149e8c516)) (leaf 0x1d62bc558a3)) (.fork (leaf 0x1b21642b849) (leaf 0x110a1f))) (.fork (.fork (leaf 0x107131) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021e42c839) (leaf 0xe65c5250)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xd219c32849) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13e2744d81b) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1656c3298)) (leaf 0x1622b454831)) (.fork (leaf 0xd619c32863) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee37c6b857)) (.fork (leaf 0x13e2444788b) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x10f1c5)) (.fork (leaf 0x1de1bc3382f) (leaf 0x121892))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1f63ac5586b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1346614c0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x157ea8290)) (leaf 0x1de2fc588af)) (.fork (leaf 0xba1542681d) (leaf 0x12222408809))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1b635c69853)) (.fork (leaf 0x12622c41803) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xda1ac3284d) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1da39462865)) (.fork (leaf 0x1ba2844e81d) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1548f8)) (leaf 0x1722dc59897)) (.fork (leaf 0x1ca1d432845) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f636c6985b)) (.fork (leaf 0x1aa2744a893) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1b633c6588b)) (.fork (leaf 0xf21d439865) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13f6774ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(prev h 43 7 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 51 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 47 7 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1438d6)) (leaf 0x1722a453889)) (.fork (leaf 0x1ae15c29847) (leaf 0x1f23dc6b8b7))) (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ba3346284d)) (.fork (leaf 0xf21dc39857) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x15787e)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xd219c31847) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x16e27c4b893) (leaf 0x110619268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x15d6b3564)) (leaf 0x1de2bc4782f)) (.fork (leaf 0xbe16c2b84f) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x11e23445883) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x18e31461883)) (.fork (leaf 0x1da1b43284d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12be50278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1468dc)) (leaf 0x17a2c45682d)) (.fork (leaf 0x1b61742d81b) (leaf 0x87))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1c234467891)) (.fork (leaf 0x1f61ec3983b) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xf21a432849) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023846f8d1)) (.fork (leaf 0x17627c4d81b) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x16ced229c)) (leaf 0x3643c85d0b616628849032)) (.fork (leaf 0xe619c31843) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x14224447889) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1d232463889)) (.fork (leaf 0x1021c434831) (leaf 0xd259d338))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1822844e899) (leaf 0x1386694d0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 42 1 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(prev h 49 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 53 7 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x148e8a512)) (leaf 0x1762b45588b)) (.fork (leaf 0xc21642b849) (leaf 0x1fe3ec758db))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be33c4784f)) (.fork (leaf 0x1021e43a869) (leaf 0xe45c1380)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1722d44c839)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ba3544e85d)) (.fork (leaf 0x13e2744d893) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x14c868)) (leaf 0x1822c457831)) (.fork (leaf 0x1021842e851) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ee35c698c7)) (.fork (leaf 0x19a2744680d) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1aa33462845)) (.fork (leaf 0xde1ac2782f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1f63ac7186b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13365f4bc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x155ea4290)) (leaf 0x1622bc5582f)) (.fork (leaf 0xc21742a84d) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1b635469893)) (.fork (leaf 0x2022043f861) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1538f6)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0x1ca1a432825) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1a62cc49883) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1d63346588b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13de744e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(prev h 43 5 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(inc h 47 3 (by decide))⟩,(up h 87 [88, 85, 23] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(pinD h 58 1 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x146685286)) (leaf 0x3a05c0b015229852028)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x2023e47b8d9))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xee1cc2b837) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x2b9)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xde19c31827) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1b22644b889) (leaf 0x1358ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x14b8e6)) (leaf 0x1822c4578ad)) (.fork (leaf 0x1be17c2b81f) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x15a2744688b) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21bc3384f) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1f63b47586b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x12fe5827a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1478de)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0xc21742d84d) (leaf 0x73066))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1c234466891)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1d61bc3686b) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1d2394718c5)) (.fork (leaf 0x13a26c4a88d) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1518f2)) (leaf 0x17a2e45a895)) (.fork (leaf 0xea1b434865) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1a22c448889) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x19e334658c3)) (.fork (leaf 0xea1cc29833) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1da394668ad)) (.fork (leaf 0x15629451883) (leaf 0x13b66f280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 42 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(start h 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 46 1 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(filled h 50 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x14be9051e)) (leaf 0x1d62bc5582b)) (.fork (leaf 0xc21642a849) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1a233c668c9)) (.fork (leaf 0xfa1ec3983b) (leaf 0xe75c7250)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1762ac4d83b)) (.fork (leaf 0xe21a433829) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1b62744d88b) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x14d86a)) (leaf 0x16e2d459893)) (.fork (leaf 0xe61ac32863) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19e27c4888f) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ae33c638c3)) (.fork (leaf 0x108a0f) (leaf 0xced96242))) (.fork (.fork (leaf 0xe615429813) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x14227c4e891) (leaf 0x13666527e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x159eac292)) (leaf 0x15e2ac5382f)) (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1aa34c62895)) (.fork (leaf 0x18624c41803) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xda1ac2682d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x17a2744681d) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1558fa)) (leaf 0x1722dc4b837)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1d636c6584b)) (.fork (leaf 0xea1cc32855) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ca2b452825) (leaf 0x14167b284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(prev h 44 4 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 48 4 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x142e7e284)) (leaf 0x15229c52889)) (.fork (leaf 0x1ae17c2b853) (leaf 0x1ea3945a875))) (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1da3446684d)) (.fork (leaf 0x108175) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1887092ac)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xde1a433863) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1348b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x14a8e4)) (leaf 0x17e2bc4782f)) (.fork (leaf 0xc217c2b81f) (leaf 0xba1540e815))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1ba3544a855)) (.fork (leaf 0x19226444809) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x202304588a1)) (.fork (leaf 0xfa1b43282d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13c848)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x14d693524)) (leaf 0x1622b45282d)) (.fork (leaf 0x1b61742d84b) (leaf 0x85))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1e2344678c9)) (.fork (leaf 0xf61cc3583b) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1d21a433829) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1b627c4d88b) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x14e8ec)) (leaf 0x1762dc598a3)) (.fork (leaf 0xd619c31843) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x10413f) (leaf 0x1b235c64859)) (.fork (leaf 0x19e2bc4780f) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1a232463889)) (.fork (leaf 0x1021c436869) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1822844f891) (leaf 0x137e684ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 41 7 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(inc h 61 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 44 7 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x148689510)) (leaf 0x1762b4558a3)) (.fork (leaf 0xb215c2a819) (leaf 0x1fa3ec758bb))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1be3446784f)) (.fork (leaf 0x1021e43b869) (leaf 0xe3dc037e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1822e45a839)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ba3546689d)) (.fork (leaf 0x1b22e44c889) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1626bd296)) (leaf 0x1622bc54831)) (.fork (leaf 0x1021842f821) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ee3646b857)) (.fork (leaf 0x19a2b44e88d) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ca354648c5)) (.fork (leaf 0xfe1bc3584f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1f63ac718cb)) (.fork (leaf 0x17e27c4b81f) (leaf 0x132e5e27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x148860)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0xba16c2681d) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1ae35469853)) (.fork (leaf 0x2022043f87d) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1d61ac3184b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ca38c62865)) (.fork (leaf 0x1ba2844e895) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x17aeee2a4)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xd219422825) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1be36c6989b)) (.fork (leaf 0x16626c49883) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1d636c668cb)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1e23bc758af)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13d673282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(prev h 43 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(inc h 50 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(pinD h 47 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 57 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x145e84286)) (leaf 0x1d22c454889)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x2023e47b8f5))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xee1cc33837) (leaf 0x12781e)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x2b5)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xee1bc33863) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1422644b889) (leaf 0x111e1c268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x15eeb656a)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xbe15c2781f) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x15a2444688b) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x19a324628c3)) (.fork (leaf 0xe21bc3584f) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1be2844f88f) (leaf 0x13d8ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x150e9a28c)) (leaf 0x1da2f45682d)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x6a054))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021f43a85d) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x17a2d45683d)) (.fork (leaf 0x104169) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1d6394718a3)) (.fork (leaf 0x17a2844e89b) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1736df2a0)) (leaf 0x16a2cc52895)) (.fork (leaf 0x1ca19431845) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1b23544c859)) (.fork (leaf 0x16228448889) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1d236464889)) (.fork (leaf 0xf61d439833) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1c22844e821) (leaf 0x13ae6e280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 42 6 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(start h 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(prev h 49 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 45 7 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(inc h 55 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x14b68f28a)) (leaf 0x1d62ec578ab)) (.fork (leaf 0x1b21e42c857) (leaf 0x2023f47d8bd))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1ec3986b) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1d21a433865) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1b62744d893) (leaf 0x11762744c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x165ec4298)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xce19431843) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee35c63857)) (.fork (leaf 0x19e2444788b) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ae324638c3)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x134e624c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1498e2)) (leaf 0x1622bc4782f)) (.fork (leaf 0xfa1742a81d) (leaf 0x15222414809))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1b235469895)) (.fork (leaf 0x18622c41803) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xfa1b43584d) (leaf 0x11d88a))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x17a2744a81d) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x181efc2a8)) (leaf 0x1722dc53897)) (.fork (leaf 0x1ca19422825) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f636c6589b)) (.fork (leaf 0x16a2744c895) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1d636c658c3)) (.fork (leaf 0xfa1d439865) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023c4688b1)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1428d4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 44 3 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 51 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(inc h 59 7 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x144e82286)) (leaf 0x1622a452889)) (.fork (leaf 0x1ae17c2b847) (leaf 0x1ee35c5b877))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da3346284d)) (.fork (leaf 0xf21dc33857) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x18bf102ae)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xee1bc34867) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x110e1a268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x15deb4566)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0xbe16c2b81f) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x15623445883) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1a631c61883)) (.fork (leaf 0x1da1b42682d) (leaf 0xc4581300))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f23a472869)) (.fork (leaf 0x14227c4d897) (leaf 0x12ce52278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x14f69728c)) (leaf 0x1da2b45288d)) (.fork (leaf 0x1b616c2984b) (leaf 0x5602c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e234467891)) (.fork (leaf 0x1f61ec3583b) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1822f45a89d)) (.fork (leaf 0x1d21e434865) (leaf 0x11a804))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023846c8a1)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x16fed829e)) (leaf 0x17a2e45a8b3)) (.fork (leaf 0x1c61cc33863) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1c23646a859)) (.fork (leaf 0x1a224447889) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1b232462889)) (.fork (leaf 0xf61dc3a873) (leaf 0x123816))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1422744c821) (leaf 0x1408d0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 42 4 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 62 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(prev h 49 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 45 4 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 54 6 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x14968b514)) (leaf 0x1d62b45588b)) (.fork (leaf 0x1b21842c857) (leaf 0x1f63ac6d8bb))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021e43a839) (leaf 0x1288a0)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x17a2ec5983b)) (.fork (leaf 0xe21a433865) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x17627c4e89b) (leaf 0x13683c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x164ec2298)) (leaf 0x1622bc48831)) (.fork (leaf 0x1021842c851) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ae34c4b857)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ca35462845)) (.fork (leaf 0xfe1bc3382f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1d638c5586b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x133e604be)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x156ea6290)) (leaf 0x1622bc5382f)) (.fork (leaf 0xc21742681d) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1b635c698c3)) (.fork (leaf 0x2022043e861) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe21b43582d) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ba2f45089d) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x17e6f52a6)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0x1ca1d436865) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1b634c6585b)) (.fork (leaf 0x16a2644a893) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d633c658c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12589a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13ee76282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(prev h 43 6 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 51 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 47 5 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(inc h 58 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x144858)) (leaf 0x1762bc568ab)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x2023e47a8b9))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe1dc33837) (leaf 0xe2dbe37a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x2bd)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xde19c23827) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1722644a889) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1616bb296)) (leaf 0x1e22c4578ad)) (.fork (leaf 0x10915f) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1be3646b857)) (.fork (leaf 0x19a2b44688b) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ca334628c3)) (.fork (leaf 0xfe1bc35867) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1be27c4d897) (leaf 0x130e5a27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x152e9e28e)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xba16c2a84d) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1a233448851)) (.fork (leaf 0x1021fc3b86f) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1d61bc35863) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1d239471865)) (.fork (leaf 0x17a2744d88d) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1776e72a2)) (leaf 0x1722d452895)) (.fork (leaf 0x1ca1b434865) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f63746d89b)) (.fork (leaf 0x13625449883) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d633c668cb)) (.fork (leaf 0xee1cc29833) (leaf 0x124818))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1da3945686d)) (.fork (leaf 0x1c629451883) (leaf 0x13be70280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(start h 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 50 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 46 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 56 7 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x14c691520)) (leaf 0x1d62ec5588b)) (.fork (leaf 0xf21642a849) (leaf 0x2023fc778df))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e2344678cd)) (.fork (leaf 0xfe1ec3983b) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1822f45d8b5)) (.fork (leaf 0xf21a433849) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1be36c6789f)) (.fork (leaf 0x1b62744d81b) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x168eca592)) (leaf 0x1762d4598a3)) (.fork (leaf 0xd619431823) (leaf 0x20230440841))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15e27c4788b) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0x1021c43786d) (leaf 0x122814))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1c22844f89d) (leaf 0x136e664ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x15a6ad292)) (leaf 0x15e2ac4782f)) (.fork (leaf 0xc217c2d857) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x13224444809) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xe21b43284d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1857032aa)) (leaf 0x16e2cc53897)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x16a2744a815) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1a23346288d)) (.fork (leaf 0x1ea1d439855) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x141e7c284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 44 5 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(prev h 52 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 48 5 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 60 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x14267d4f8)) (leaf 0x16e2bc53827)) (.fork (leaf 0xbe15c29847) (leaf 0x1ea3946a8b5))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1da3446688d)) (.fork (leaf 0x102175) (leaf 0xdedb624c)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1568fc)) (leaf 0x16e29c4b837)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x109145) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x16e27c4c897) (leaf 0x134838))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x14a864)) (leaf 0x1de2bc5382f)) (.fork (leaf 0xc217c2b84f) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ea3746a855)) (.fork (leaf 0x15226444809) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x2023045e8a1)) (.fork (leaf 0xfa1b43284d) (leaf 0x11e88c))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12a64d276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x14d69328a)) (leaf 0x1622b45288d)) (.fork (leaf 0x1b61742d853) (leaf 0x5))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1c2344678c9)) (.fork (leaf 0xf61cc3585b) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1d21a433849) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1be35c6789f)) (.fork (leaf 0x17627c4d88b) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x14e86c)) (leaf 0x16a2cc51833)) (.fork (leaf 0xe61ac33863) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1b235c6a859)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x19231c62889)) (.fork (leaf 0x1021c437831) (leaf 0xd159b244))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1c22844f899) (leaf 0x137e6827e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 41 6 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨(up h 43 [41, 47, 35] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 44 7 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x148689288)) (leaf 0x15e2b45582b)) (.fork (leaf 0xf21642b855) (leaf 0x1fa3ec758db))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1be3446788f)) (.fork (leaf 0x1ee1dc33857) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f22e45b899)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1b22844c889) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x161ebc576)) (leaf 0x1e22c4578a9)) (.fork (leaf 0x1021842f851) (leaf 0x15a29416825))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1b235c63857)) (.fork (leaf 0x19a2b44888d) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ca334648c5)) (.fork (leaf 0x1de1bc35867) (leaf 0x120890))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13e8cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1546a128e)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xfa1742d84d) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ae35469893)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1d61bc3582b) (leaf 0xb956b236))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ca38c628a5)) (.fork (leaf 0x17a2744d81d) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x17a6ed2a4)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0x1ca1d434865) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1a625c49883) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d6334658c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1c62cc51883) (leaf 0x1418d2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 43 4 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(prev h 50 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 46 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(inc h 57 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x145683504)) (leaf 0x1722c454889)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1161f7))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xee1cc33857) (leaf 0xe0dba372)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x2b3)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xee1a433847) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x13225c4a889) (leaf 0x11161b434))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x15eeb6294)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xfe17c2b84f) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x13a2444688b) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe21bc35867) (leaf 0x11f88e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1de3b47586b)) (.fork (leaf 0x17e2844f88f) (leaf 0x13d84a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x15069928c)) (leaf 0x1da2f45688d)) (.fork (leaf 0x1b616c2581b) (leaf 0x6604c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1c2344668c9)) (.fork (leaf 0x104a07) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xb5563234))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1d6394718c3)) (.fork (leaf 0x1422744d88d) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1508f0)) (leaf 0x1ea2f45a8b3)) (.fork (leaf 0x1ca1b432863) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1f23646a859)) (.fork (leaf 0x1a224446889) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1d234464889)) (.fork (leaf 0xf61d439853) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1822844e821) (leaf 0x13a66d4d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 42 5 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(bitC h 58 1 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(start h 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 49 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 45 6 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(filled h 37 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x14585a)) (leaf 0x1762bc5588b)) (.fork (leaf 0xf21642b819) (leaf 0x2023f47d8ed))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe65c5388)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1762cc5583b)) (.fork (leaf 0xd219c32829) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1c237c6789f)) (.fork (leaf 0x1762744d893) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1656c3584)) (leaf 0x1622b448831)) (.fork (leaf 0xe619c32863) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1be35c4b857)) (.fork (leaf 0x15e2444788b) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x19e324638c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1d632c5586b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x134e6227c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x149862)) (leaf 0x1de2c45788f)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1b2354698c5)) (.fork (leaf 0x14622c41803) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x17e2dc5789f)) (.fork (leaf 0xda1ac3282d) (leaf 0x11d80a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ca31452865)) (.fork (leaf 0x13a2544681d) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1816fb2a8)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1ca1d432825) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1d633c6588b)) (.fork (leaf 0xf21d439855) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x142854)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(prev h 51 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(inc h 59 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x144681286)) (leaf 0x1d22a453889)) (.fork (leaf 0x1ae15c29817) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da3346288d)) (.fork (leaf 0xf21dc39837) (leaf 0xdfdb836e)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1578fe)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xd219c31827) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x110619430))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x15deb4294)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0xfe17c2d857) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x13623445883) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1c631461883)) (.fork (leaf 0xfa1b42682d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12c651278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x14ee9628c)) (leaf 0x1da2c45688d)) (.fork (leaf 0x1b617c2d84b) (leaf 0x4f01e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1c234467851)) (.fork (leaf 0xf61ac2d83b) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1822f45a8ad)) (.fork (leaf 0xf21a432829) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023846c8d1)) (.fork (leaf 0x1b627c4d81b) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x14f8ee)) (leaf 0x1111b3)) (.fork (leaf 0xe619c31823) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1c23646a899)) (.fork (leaf 0x16224447889) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1a232462889)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1c22844e899) (leaf 0x140850)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 42 3 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(pinD h 62 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 49 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 45 3 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(filled h 14 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 54 1 (by decide))⟩,(bitC h 24 1 2 (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x14968b288)) (leaf 0x1d62ec568ab)) (.fork (leaf 0xc21642b819) (leaf 0x1fe3ec758bb))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021e43a859) (leaf 0x128820)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f22e45a839)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x13e2744d88b) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x14c8e8)) (leaf 0x1e22c457891)) (.fork (leaf 0x1021842e821) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee35c69857)) (.fork (leaf 0x19a2b44680d) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ca33462845)) (.fork (leaf 0xfe1bc3384f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1d638c6586b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x133e6027c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1566a5290)) (leaf 0x1622bc5388f)) (.fork (leaf 0xc21742a81d) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1b635469853)) (.fork (leaf 0x2022043f841) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe21b435865) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1d2394628a5)) (.fork (leaf 0x1422744681d) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x17def42a6)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xea1b432845) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1be36c4d85b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1b633c658c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12581a))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13e675282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 43 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(pinD h 51 1 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(inc h 47 4 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(inc h 58 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x146685508)) (leaf 0x15e2b4558a3)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x2023e47a8e9))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ee1dc39837) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x2bb)) (leaf 0x1722dc5a899)) (.fork (leaf 0xce18c23827) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1422644a889) (leaf 0x11361f26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x160eba296)) (leaf 0x1622bc56891)) (.fork (leaf 0x2bc3783f0600be1682701e) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1be3646b897)) (.fork (leaf 0x19a2744688b) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1aa334628c3)) (.fork (leaf 0xe21bc3382f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1f63bc758e3)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13065927a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x15269d28e)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0xc21742d81d) (leaf 0x79072))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e234466891)) (.fork (leaf 0x1021fc3d86f) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1d61b43582b) (leaf 0x11b806))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1d2394718a5)) (.fork (leaf 0x1ba2744d895) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x176ee62a2)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xda1a432845) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ba36c6985b)) (.fork (leaf 0x340580a012223846010) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1b633c668cb)) (.fork (leaf 0xee1cc31833) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1da3946686d)) (.fork (leaf 0x16629451883) (leaf 0x13b66f4dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 42 7 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(start h 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 50 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(low h 47 [48, 45, 39, 63, 15, 111] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 46 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(inc h 56 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x14c69128a)) (leaf 0x1d62ec558a3)) (.fork (leaf 0xc21642a819) (leaf 0x2023fc7b8df))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c2344678cd)) (.fork (leaf 0xfa1ec3585b) (leaf 0xe75c738c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1d21c434867) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x168eca29a)) (leaf 0x16e2d459833)) (.fork (leaf 0xd619431843) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x19e31c61847)) (.fork (leaf 0x10a16f) (leaf 0xcf597242))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1822844f89d) (leaf 0x136e6627e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x159eac556)) (leaf 0x17e2bc5588f)) (.fork (leaf 0x10815d) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1aa34c62855)) (.fork (leaf 0x18628c41803) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1da1b43584d) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ba2744681d) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x184f022aa)) (leaf 0x17e2dc59837)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ba344668c5)) (.fork (leaf 0x1ea1d439865) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ca2d452825) (leaf 0x14167b4f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 44 5 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 52 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(prev h 48 4 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 60 6 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x142e7e4fa)) (leaf 0x1622a453889)) (.fork (leaf 0xae14c23817) (leaf 0x1ea3545a875))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1a23344684d)) (.fork (leaf 0xf21dc39867) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x188f0a2ac)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xee1a433863) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10fe18268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x15d6b3294)) (leaf 0x1de2fc5782f)) (.fork (leaf 0xc217c2781f) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1aa3144a855)) (.fork (leaf 0x1922a444809) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xda1942682d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1e23a472869)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13c8c8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x14685c)) (leaf 0x17a2c45688d)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x7))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1a233c64851)) (.fork (leaf 0xf61cc2d83b) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1d21c434865) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x116a2b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x16c6d129c)) (leaf 0x1762dc59893)) (.fork (leaf 0xd619c31823) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x10813f) (leaf 0x1b235c4c859)) (.fork (leaf 0x12223c46889) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1b232463889)) (.fork (leaf 0x1021c434851) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1c22844f891) (leaf 0x13866927e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 41 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(inc h 61 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 49 4 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 53 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x148e8a288)) (leaf 0x1d62b4558a3)) (.fork (leaf 0x1b21642b855) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1de37c6784f)) (.fork (leaf 0x1021e43b839) (leaf 0xe45c124e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1722d454839)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1626bd578)) (leaf 0x1822c457891)) (.fork (leaf 0x1021842e859) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1b235c4b857)) (.fork (leaf 0x15a2744680d) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ca354668c5)) (.fork (leaf 0xfe1bc3582f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13365f27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1488e0)) (leaf 0x1622bc5588f)) (.fork (leaf 0xfa1742d81d) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1b6354698c3)) (.fork (leaf 0x2022043f879) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1822fc5789f)) (.fork (leaf 0x1d61ac3182b) (leaf 0xba56d236))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1da3a4728c5)) (.fork (leaf 0x17a2844e88d) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x153876)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0x1ca1a432845) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1be36c6985b)) (.fork (leaf 0x1a626c49883) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1b63346588b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1e23bc678af)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13de74282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 43 5 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(prev h 50 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(pinD h 58 0 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x145e84506)) (leaf 0x1d22e454889)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x2023e47b8e9))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ee1dc39867) (leaf 0x12789e)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x2b7)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xde19c31847) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1722644b889) (leaf 0x111e1c436))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x14b866)) (leaf 0x1622bc568a9)) (.fork (leaf 0xfe17c2b81f) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1be3646b8c7)) (.fork (leaf 0x19a2444688b) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1aa324628c3)) (.fork (leaf 0xe21bc3582f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1f63b4758ab)) (.fork (leaf 0x14227c4781f) (leaf 0x12f65727a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x14785e)) (leaf 0x1da2b44682d)) (.fork (leaf 0xc21742d855) (leaf 0x72064))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1a233464851)) (.fork (leaf 0x1021f43a83d) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x107169) (leaf 0xb6565234))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1d639471863)) (.fork (leaf 0x1422744d81d) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x173ee02a0)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x1ca19431825) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f637c6e8db)) (.fork (leaf 0x1a228448889) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xea1cc31833) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14e29451883) (leaf 0x13ae6e4da)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 42 6 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(filled h 49 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 55 7 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x14be9028a)) (leaf 0x1d62bc5588b)) (.fork (leaf 0x1b21642b819) (leaf 0x2023f47a8bd))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfa1ec3985b) (leaf 0xe6dc638a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f62ec5983b)) (.fork (leaf 0xe21a433849) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1762744d88b) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x165ec4586)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xce19431823) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ae31c4b857)) (.fork (leaf 0x15e27c4888f) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ae33c648c7)) (.fork (leaf 0x10716f) (leaf 0xce595242))) (.fork (.fork (leaf 0xe615429843) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x14227c4e899) (leaf 0x13f84e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1596ab292)) (leaf 0x15e2ac5388f)) (.fork (leaf 0xfa1742681d) (leaf 0x19222424809))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1ba354698c5)) (.fork (leaf 0x14624c41803) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x17e2dc5783f)) (.fork (leaf 0xfa1b43582d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x15587a)) (leaf 0x1722dc53837)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f636c6585b)) (.fork (leaf 0x1aa2744c895) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1d636c6588b)) (.fork (leaf 0xfa1d439855) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16a2b452825) (leaf 0x140e7a284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 44 4 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(prev h 51 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 48 3 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x144e82502)) (leaf 0x1722a452889)) (.fork (leaf 0x1ae1dc2b847) (leaf 0x3ec3f87c0f71e43986b076))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x19a3144684d)) (.fork (leaf 0xfe1dc39867) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x18c7112ae)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xde1a433847) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1c23746d89d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x110e1a432))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x15e6b5294)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xfe17c2d84f) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x13623c45883) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c631c61883)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1d239464869)) (.fork (leaf 0x14227c4b88f) (leaf 0x12d653278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x14f69752c)) (leaf 0x15a2944682d)) (.fork (leaf 0x1b616c2981b) (leaf 0x5a034))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e234467851)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1822f45689d)) (.fork (leaf 0x1d21a432849) (leaf 0xb4561234))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x202384688a1)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1706d929e)) (leaf 0x17a2d4598a5)) (.fork (leaf 0xe61ac31843) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1b235464859)) (.fork (leaf 0x14224446889) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1d232462889)) (.fork (leaf 0xee1d439833) (leaf 0x123896))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1c22844e891) (leaf 0x139e6c280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 42 4 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(inc h 62 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 49 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(prev h 45 4 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(filled h 25 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 54 7 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x149e8c288)) (leaf 0x1762bc558a3)) (.fork (leaf 0xf21642b849) (leaf 0x1f63ac6d87b))) (.fork (.fork (leaf 0x104131) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1021e434859) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xf21a433865) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1368bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x164ec2582)) (leaf 0x1e22c457831)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1be35c63857)) (.fork (leaf 0x11218d) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xde19c2782f) (leaf 0x121812))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1f63ac6586b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13466127c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1576a7290)) (leaf 0x17e2c45788f)) (.fork (leaf 0xfa1742a84d) (leaf 0x18620c21803))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1b635c69893)) (.fork (leaf 0x2022043c861) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x17e2ec5789f)) (.fork (leaf 0xfa1b435865) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1da394628a5)) (.fork (leaf 0x17a2844e81d) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x154878)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xea19422825) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f636c6989b)) (.fork (leaf 0x16a2744a893) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1d636c678cb)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1de33c5786f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13f677282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 43 7 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 51 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 47 6 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1448d8)) (leaf 0x15e2b45588b)) (.fork (leaf 0xc21642b855) (leaf 0x2023e4748d9))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe1dc2b837) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x2bf)) (leaf 0x1722dc5a839)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1b22644a889) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1616bb574)) (leaf 0x1622bc56831)) (.fork (leaf 0x10aa13) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x15a2744888d) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ca354628c3)) (.fork (leaf 0xde1ac3384f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1de3ac7186b)) (.fork (leaf 0x13e26c4781f) (leaf 0x13165b27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x15369f28e)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0xfa1742d855) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021fc3785f) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1d61ec3786b) (leaf 0xb8569236))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1da39471865)) (.fork (leaf 0x13a26c4681d) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x152874)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xea1a432845) (leaf 0x20238440861))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f63746d85b)) (.fork (leaf 0x1a625449883) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x19e3346588b)) (.fork (leaf 0xf61cc31833) (leaf 0x124898))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16629c51883) (leaf 0x13be704de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(start h 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(prev h 50 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 46 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x14ce9228a)) (leaf 0x15a2ac5282d)) (.fork (leaf 0xf21642a819) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1822f45d89d)) (.fork (leaf 0xf21a433829) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x17627c4d893) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1696cb29a)) (leaf 0x1762d459893)) (.fork (leaf 0xe619431843) (leaf 0xba15426845))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19e27c4788b) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1101c7)) (.fork (leaf 0x1021c437869) (leaf 0x122894))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x14227c4e821) (leaf 0x13766727e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x15aeae292)) (leaf 0x1de2bc5388f)) (.fork (leaf 0xc217c2d84f) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ba35462895)) (.fork (leaf 0x15224444809) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xe21b43282d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x185703604)) (leaf 0x16e2cc53837)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x13e2644b893) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1a23346284d)) (.fork (leaf 0x1ea1d432855) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x141e7c4f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 44 6 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 52 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 48 6 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(prev h 60 7 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3154545821b151d0f3e2fe88e487970b9c1b243bf87720edc134430794be0c1a1c6c38d072609b21d2d11122410bd617a8f64873b0bd47b1439b85ea3d821ccc2f51ebd0e5e17a8f5c85970b2c73c4389859639da1c2c2cb1ce90e0e1658e7286fb0b2c73842d585aa39aa1bdc2d51cd10d8616a8e6686bf0b54732435d85aa398a16bc2d71c990d6616b8e4a86af0b5c724434985ae391a1a3c2d71c890d160058e3c865f0b946f3432d85ca3792195c2e51bc50ca61728de0864f0b4c6e242d985b236d2192c2d91b650b6e16d8da685d70b6c6d242cf9b2e0bac1678d8886470bac6c24321989226f218fcc450d590bfe62182fe830f311c0c341679886059a054cc47015101a66238068863b26b462b430d95fe34cc58141239896028c24a8122860f2cd457e4305912a33f44494301877e09a217ec8970fde218217dc7c50f8e319a17cc2770de629a43754127824e312a17acf5900023d6a015cc4b024600ac09442f3811a021a017cc5306ca00bc1b642f1989a2184679885e85d336f46df82dd8dfa313a053c711014e314216bce4104f6390a16ace5f1cc2060e4018c5103063162168ce4f19463942166ce7b1cfa06ce0d9882318990b2e73682831cdd0abe7168e2b193a3802081ce150206385a005c00b1c4e385470b82c900160b7c1728e27055e375c6f38df900160b941698e27055e38a47068e0f1c0237d46f282f11ba90b266f58c991bd90abe70b8e151b9a32346e7400b85e60b2c1728de905be376c16e8dcb05b236ec16b82c9059a0b4416a82af0016447c88e8d4a8017002c6ac42af855e359a16ac2d51ae10b461688d7e859b0b346c742c98592367a16bc2d71b590b2e17282df05a60b6416d8dfd1bfe37ac6f68de71bae37646e68dcf1b8e36d46d382e9059e0b2c6c38d891b0635dc0a78d7485d3365c6c88d93021a0ba2179c2e505be0b4c7088e131c020bb46fc8de71bb20bc66e28dbd190e36fa176ce011bd632546f642eb85d635cc13a8d7485d70b2c6bb42e98f36312a172cddd0502377a16fc2d305ba3722169c2df05ca0b4c16782cb1b32366c6c98d871b12360c6bb814d1ae90b9616d8da885bf0b646db42dd85ba0b6c16b8daa85bb0b646dc42db9b42000c6d142d99b5e09dc6d842d785920b4c6ce42c9859a0b246c642cd85a20b346be42d185aa0b446b742d585aa0b5c88e911b1a910b5e0058d5685ab0abc6b242d385920b3c6c542c9859a0b246bd42cd85a20b346b642d185a20b4c88d91191a8d0b4e0058d5485a30abc6b142cf85920b2c6bc42c9859a0b246b542cd859a0b3c88c91171a890b3e0058d52859b0abc6b042cb859235a416582cd222a444c6a042cd8016353a165c2af1ab90b2616482cb222e44546a142cb80163542164cd5f055f311c6ad400b98863532004c00919e2002a153c00919de002a151c00919da002a144c00919d6002a143c00919be002a003c009197a002a002c00518ee001a141c00518ea001a140c00518e6001a001c00518e2001a000c00118de000a13dc00118da000a13bc00118d6000a13ac00118d2000a138cc49188a318a136cc4718863182135cc451892317a134cc43188e3172133cc3700150996619800a84c73074005425997ea002a123cbf1001509164ea80068463274c003421f939e001a10dc9cd000d08664e48006842f271400342099386001a102c991000508064c7800283f7263400141f79312000a0f8c9850015078e4c1800a83ab260400541d3902e001a0e8c815000d073e40980068393204400341b9901e001a0d6c80d000d069e40480068347201c00341a1900a001a0cfc7e3000506763ef800283371f5c00141998e4a001a0cbc723000d0656390800683271c7400341918e36001a0c7c719000d063638b800683171c5400341858e26001a0bdc6e9000505de371800282e71b8400141718dbe000a0b7c6dd0005059636c800682c71b5400341618da6001a0afc6d1000d0566367800682af1b3400341558d92001a0a9c6c7000d05463468002829f1a2c001414d8d12000a0a5c0070d0e00120a4c0070d0a00120a3c0070d0600120a2c0070d0200120a1c0070cfe001209ec0070cfa0012097c0030cf60002092c0030cf2000208dc0030cee000208bc0030cea000207fc0030ce6000207cc0030ce20002079c0090cde002a078c0090cda002a076c0090cca002a075c661001103a632a800881cf18c400440d98c560022069c6290011033e3138008817f170c00440bd8b7a002205dc32f000902e61968004816f0c9c00240b5864a0012059c323000902c61908004815f0c7400240ad85be0002042c2d90001020e16b800080ff0b3c004407d859a002203dc19f000901e60ce800480ef06640024075832e0012039c195000901c60c9800480df0644002406d82aa0002033c14f000101960a6800080c3052c000405b817a0012026c0b90009012e05b8004808702cc002403b8162001201bc085000100d60418000806301fc002402f80f20012016c071000900ae0378004805300bc0004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x18a64308c4c8c4f216c626462596fe315a30dc2a7187100260048c3e8c2f2394627460f96ea315a2f2c5e518b518363d78c4a8bff09dc37545fd8f66312a2fdc7a9189517763d88c4a8a7b1eac62545378f5a312a1abc0090cc50cae29b853d18c90b6e13d88c3046e1f944008c5081930d5c0648e35055e38ac7168e370f7e312c70b8e1b1c0a0b6c6f580e11bd90b266f5874b1bd903262ee832b1c2e3854164832b1c2a177406482db1c0e37bc194858305d20c9417585a30646360463e8d828593380470282c905b503266f580c91bd907660ec8c4c8bf32c5439d830c81af037406b82688beb3abc44f8eb0825304a462545f195962b4463345a38b463652195c32b1c3d163e2c790e48bd3163c87145dd86563882174c2e91b81160e2c18dd08063314c023803106cd176e62880a30582092a2eccc4f0df21756627891b11d1174e2d5859918c90e567e583951f99173614086f915aa1c9a2e5cf03123e3c122e4d01d1586407a05acc5306ca02d41b345c7915a08a413885c5800a09b22e1cf3f056e3cf22e0cf111e263c0c7828ef719723bba2dfcacd18cd0da61b48c528b7b0c6429445bb8302149a2d8cc510c42026c12545a981be191c14c45a797da13b45da45a5957e2aec63344298852316a15fc827105a09aa15bc2b7057e31444bd8c4a8a470a7c14744fd853e0a3c1a2c241047e09a2196c70f0f510c9e41d883d04d50bb62918c5885cb16bc27e42df84ea1a4216bc837106209aa16acc4f11da345c47442d38fda2392168ca6914ce09aa096cc4b024e322c09642cb8846107c6324103960234ec57e400b85a2169416582d505b2397416b832d064e002c16982df05ca38f47158e3f1bd60bb40818ded1c5a1d446df41039b8a37640818ded1bd638b47158dcd1b9e03f43c68c4a8207379c6ea8de51bf638340818e22864f0c9c6fa8345055e3822196c345055e0cb47068e25001638fa2d2c2cd1d0d0b4674d8e990b4a3a241688e8a8b4b0b6472c837b07120d661668e8485b30d642d2832b1c4a0b641968e0e8b4b38ec1958e1f1c2a385c71c8e2d193e38aa195c2d91c16382417682db859e37c216cc2cf064e37da167c32b0b4a169c16c82db0b460b3a2d3c2e91b8516962c18dd28b4736443628d92800f3d2c0038f4c8b373e140028f868b2f3e4c4fc8f948b2b165462590590932415a2cad057168a41622c8cc530b22315c8618bdd2189164662690c30b1a43122c7d0e10a02437a2c4d101054e440a197d1090012442a196c3271bf60cbc2c182df1bad0c9e196858905d20c9a2c4c5831ba9161e7bc8c5906363dda125c24b18a116163fa88e48b0737340528dce8aff38ac71687d10f9a09c22becfc51fb23f6c7e58fcd1f7e33447db457784e20a0413642198d3e218a104cc57043208245ba45758a0217b22b9ca35145e086435c82708ad7290c2b54571977a34d45db456f8dea23ba2b6c8eb189d15ae52482708ab72f345dd45518e561a64348454f83060294481824a8a9b1ca4395826a874f0e9c629454b98a2312c38187ab032a243a2a4d0a90a7642aa2a3c88f03460594138453598ae2dec6948b7c8a67312c0c781970f5514c65448c548a5f238c627452d845631920d1c88b0346223a295c3a9073e09b2289c9731002222a287cc530b1a00ba286cc4b12e6222c23d87ff0e0609c2283cf031e0a24ac62743bba03a407c25d8ad318a90c061dd83008a072edc68f8bbe8a0313d462b44ff8bd2316a058c4110162105a27ec3190a3d13ee5a98b5504d513e642e8c4c89ef315c0028b8f0aa506860d081ad111913d66028c4e89e7312c3d6818b09e31ee4138404587fe09b402280fa89df05fc12544ed93da27cc13544d18196033413444cf89a2133c13444eb98aa2a3c6948a908317312c3d6818b0f5113a65458c5489cf2ddc62b44e5880a104c271cacf15aa09c2270cbb516ae315a26fcacf159a2b5413888a718cd137615c84db834a10f226cc529194a148a26bcb2d1676319a26ac30f0862104a269c89319f22242263ceb51d9504ae0958c4a89832a4c62a4289a1a20a2486944bf99660a3a25ec2b108ed12ee80e8427203d00e601c8c52814f0ebc2f440a5814a029c62544b99fde401225bd065050e419a25acbed178112ae87584aa8967130c2f144b199aa17aa256c91318a1122e24590f48957122c87944a989521eba253c75b0eca129c254ccf90f61090e6288243189e246448944a78eb61d943d744a5968a1b0c23d44a38e521baa250ca3519fa28ca245d0ef054643c223dc47b189511e662586c308f1120662587610eda1eba23dc7a91a161eaa23ccc4b12de1cb43d44477846e0a3223ac821178111b63978b3d160111ae4a88c4e88cf06540dc827088c3222c68d888c88bf1e04685877e88b7065c1384457989a216c68d8858889326e45154407880e3152223c2a30c65111615c8296887f0ce4199826888070d0c201443d852e32dc148443b884a108413644398c8a08fc0e1828c885f130c214c6150bc5103e30d8c0d18a1101655e8404881b2c4c5858c6688130f1c1e48268880f086c5478405958209c2201c33d04d110066288615013a092a1ffc131026609b21fecc510c32028412543fb980e17aa1fbc6190bc50f965308a6304d50f562f183d387860f04134425398a2094c653824e8437) (ReplayFast.packedGroup 6 0x196a39fc48d018e1152393ca2b145e085c2a3472598b613362668c588e4720d45f68bb48a1f0a0c21d402f805e143c5ee8c4c8e431bdc3db8784843f18ac10f84e68e3f1fcc33046fd81a21bf238ec2e705c11c6e18a82e080cb019c03285e28e3324ec11b896b18a11c5e62d86190bc608f411d82688e2b0834108843a8e27132c264826883af075c65481d88e230834108826c8dff037c24684548dfb0ac414f81a50531136626c8c5889eb13d462b41c1807e070431846eb8e7e17fa374c9b90cb51b9e815902d097640447f98ffc8dcb3164310817f0a3d1a5e843909a873341e482683988d1b408c81b468b9ff2404a344cff920191a1e7e88fe68d0b3e9c7dd45979f4e3f02192c3250b2d0e5e1cb85968d073c2478e46818b463bca33fcedd1de519f676e8ef886fb0df476542cd859a3a9a329ce8f1d4d19461668ea08c073a3c75045c38b361a34812459b8b0e1a2c80745878b0e1a247fd458786be1a1c7f4435f800e170c7e94007800e166c7de40078b0e0c941af80071edd161e2c38fa8864b180c19286851e69180e2e386831e3d171e2dc86811e1516e62d1867f1de9168e2d1867d1dbd168e1be85a31d990df61ae837d1d6d0d76166835d1d450bce13b8013077e0bca166c347059a3a42019c00f001a09d402f843f0065021e13b80cb011a08d4043449b8932126a2bbc3a9148e29441cf85768b6f229411085c68b233044465449f986226fa24ec49f09390c0e24f830280d7127c035458f8b7216da2abc5b90aad05ae2dc816a8aab194c2aa42c58ca60b12117c653045d062632981888b13194430142cf859e1a5a175c2cf1c360bac2c88e32868f0b3c1a385891c390a26144858e8d1f1a3c2c746e3a14e42da370d0a5216d1b7e85390b48dbb429485a46dba102425236cd08121251b5e821839c8dab406c81846d3a03240c2368d01b205d1b3e80c902e8d9b3fbc80346cb9fe24012364cfc71fb91b1e7e48fdc8d673f247ef46ad870a3eca17acf2905e91aae79582f48d533c0478a46a59dfe3c52351cf011e2d1a867698ee88d3b3b54775400b80163b0a34dc00b1d811a5e70d8346859f1a5c1678df28d2f37bc703432fa1f20cba1c4d0f7065d0dee87c90fc86b343dc87e40c981923aaa191c0c91d51002e064800b1d590b661918e9281931a5c1ac838906f6032416c8e5a8d2f0c8c74b469186463a52197d0fb065d122e876848a8b1f43742c745e9a1b617a2144d0c105111a3e85f82888b0742f42c14595a176160a1ced05507390e6e829839a896f414425b859520bd12de25b906c8d1b402c345cff70d133f94343cfcf0b873ee42cdc5871f490e167ba838487073dcc1c143619ee20d822cbcf6d06bd161e00385970b363dac2c38f7a8b37166c7c445978b2e3e5a17acf3b05e90d2679c834886533cdc19443979e660c92003c685072e001c79885c31e81001e0038f4e8d0b3c6c341cf070d033bc433fcedb0cfb3b242d1ceb306fb3a7c1aec2cd1d190d1e71882ea859b1644166837d06ba394c7178346859b0b3473f45919c3216266f78e0285d3360c17443a59b020ba2197c3a5065e1624883432f865e443a1d2c3a50b2216248824591865e4432144c289219e164486442898512435a2c1c583219a16448634583851243521cec39d0b2a418a1cec4b720e10e6e1cd859520c10e6e25b906e87330e642ca905c873312dc8354385870a0e642c38f828733166c7c843858b2e3e7a1c1c383070a161c7c043858b363e3a1c1c5971f390d861b083830b0e3dfa1c1c59b1f190d862cb8f9a86bf0d7c1b085871ef90d862cd8f8a86bf165c7cc42f585ea0d7c2e18f4886bf001c7ab4349873a0d242e18f468693001c7aa432987360ca42e18f448653001c7a9432587320c942e18f42864b001c7a8432386460e140648e5706c10c8e1668e8285d70bac1c1835f06923952175c2cd1d010ba6194858305d20c9417583230b4519ee3fd8c4e89332d1424c8c4a89bf2b4c26f43d598b6184c1ea467998b618641ea45bfa03a407c1dd85be8cef06c429145bd98b2184c2de4219989a226c10c409d84ee030404e80868aa309d42a8467584ee0284043415b84f606dc0be815a894709dc25144a5894a312a253c4a71895090e11b824285fb0bf462642c3856e0b0a1e2cc5b078a0fda217c42f18b519ce20b8cc9083119c620d8c8b082919be3c18d010f1119b657f8d0f160d19ae1478cad052517b662788ed1a0623aa2f3cc5b0bda32dc2f345eb8bd6316a2f1c5e318b519a62f68c5a8a3f147c62c466792223142332c90d18a1198e4748c4e8cc3239c627465f91da313a32ec90f18a10fb61f68c548cb700044c9465996f2315a32bc2a31841195600289d6854f0a9c32c464d85021c9a325ca9118a918fe5468c54830f060c0c340a9814a02a2170c00105c118ee5478c548c6f09ec0ad43ef87de31521f8c3f118a90fd61fa8c54895f0a1c25743f387e6315231ac283103118ce13b808686cb0d94629463184ea00ca1b1c36318a50cc600283308a43148462c45298a523162293c52718b114962928c5883c3078462641db83b63132040c0030101075e0eb8c4c83bb077462641df83be3132317c27b0fc909361268c50849f093c628425184a231421b6c36d18a50dae1b58c5286cf0d9c629462d96f6315a315cb7d18ad))) (q (ReplayFast.packedGroup 6 0x319249bc3ad062a1c7205dc0bb04d9234662687f5179a189a466c9ef167a1d1c57e484f850609c23d1cc55109e18fa1d2c3a521461b8c46f87a290370e9446688d11fb63fb47ea881a8f570e9446688d10f5524d61d287a28daf233436b439991a223341cc44b7919a12da348c8cf0d210e5e3e3839686c31f1c1b043838f8e0e0a356c7c70d590c8e467832285b3233c16c42cd85d2233c16640c9919e03222c3c2e90f8e233c2c3900c800f233c3e382e9000d0c9617487c7119e0c92340c8cf05d21a022dcc8cf05d216e22cdc2e90f8e233c2cd435f85d2233c3e3835f1fcd194617488cf0ca1171e17488cf0b8e3c721bec8cf05d20df21aec8cf05d20d721a3c8cf05d20d1a157c8cf05d20aba2d1c8cf05d2168c77c46a180161a8234ec00b0d391a3e1d2868e85130e941444583874a160a2cac3a50b291b6e46886da8db3234436c439b919a0e6a1cec8cd208a0e72499c8d120f924c6468907e925f05fc31b492b862a1042493c94311dd24860db81bb04d124560c0825092270a5464d82968e571cac41b82de9223070c0e28268921f170476b8ee0921b2f0c5e48c6691db312c0a286b709e5086662682190d3e226c476490b9252249c138490992360b52093cc4b092a04a4093809f00be09a2482c38f095e3192479cc4d053e06c40ec48ef92de20d449d431b86363162476cd1509f121467e585771f9910ce58a8850885710ac2198c6491d70cec1a0826891d306ac29148e79c5a1efc715481198aa3fd425d881091cb06f4471c2b10529237e85990992139237685488792155236e15980c50525236617488cf06ba17d42634391962a1ce457f438f871e0e4463248d7966a2c22358c6b10d2a0b7a46ac48b0bd212ac46548bb9176313a462c54518b11a6e4cf84e68017233c34d88d51d3a234c462800a91ab0c8c00548d3842a3a22468d0730e4a41d2467ce4f18ae19ec72843a597da432a174c8cf05d21a9c1d248cf989a314c1d2804f05d11f1e3e38c52919b41242399046919743fc19748c585b20322461c7410e1217fa458c0c505721f9242fc0c5035e217a454c1b1112b167c2b44893967a2102442c5f51d15220e62c83190b3e147a440c2a50fb2185a42dc1af10b521fe62a86f910f72b54298405580aa00e431842e585ca316243ccb91171e09c243bc47d08a9137606284dc90eb0294387841490db09ac16b886c90df126459c841a8eb71d6c62b486d8e8a1af416f486b861e108433842db80ba2cf4625416f84d61fb416b8c4f04d613ec16d414f82de053c13548698632122420d48638e821d1413548618d820c5a42fc05f10b50c5e17087c3062e21765f68a2a90b700f43184859829e05342fd48578c1a05542fd48558f761ef4633485398961edc38185fc863b315418e88518df613a2427cd01098121364198cff0e3d211662582710d7213ca420cbed0d860b5c393483f98961edc381860c80a700e40298630907b16842b4483b840607f429344a38e12128a38fcc4f12321c7a419cc4f12321fcc2b6482f97da1b0c5154829835e3132413c95912a20a440d28c4c8373185c0dc86628f870c4c17044738f8611cc62947c3965231523e0c0410c61069e625870f08f502560d3888c8113025404445338f861f046334191832214ca412c29f03620a42411c51f0a4e0c3c03c826c860b225c3ff830490373fac3d5d003202a1eaa3d9c191031a0b3a0cac2b10f6506360c681950a79206644b8270902f2264447481586820cec11a41918322061429e4813989e246c37c82ce8bdb313c4a589170bd920467fe82eba022409a167cc4f0cc2344c33142af859e0abc1754711811e1c423ecc29f0fb2313a407cfab1f7d203675788b11d61202e8548b912155085675782151d61202680e8437203d201e31083190822337420e480598b20bb466385269007422c84e47fd86b20e223fdceaf115a3ac23fcced91dc1138e309841a83334074271901e831f063c0c2863a832706640c9863a8fef0c5428f4235846608d413447eb855a0a423f4ca2f1a5628c23f2c29f034a0a423f1ceaf114a3ac23f0c00104d11f7e78189271e091eae36a86e70dae40fc36c839b0f551f3e48b87ce8faf1f5c62c47dd8932123451787db8d86312a299c5330c751f663fa8c4c8faf0c5426c47d5839215b23e9c2bb0b5b16b41ab47d184ea0d123e7c91d18cd1f2680a902a811302243194157828a04f40ab85468f8f3d9c17b8f688f8b0ae43d9c1bd051911de15984768f6326dc51a47af8c4e057c31447ad857e2eda3d5c6dd20fe1e8c3d4d08f0f4b428485847a38d1e165424585e906b212ac1c444dd853e1372121c23718a21e3c68482428f3f246c138479d857631923cdcee11ded1e6635d8bed14611e5e35d8bed145d1e566258b4318961c3c36185fa8f271bbc2ff4791851a32ac149478f98a21ffc48c86668f1b17f468385368f17312c3db87050c19090e11b824318a11e2641088390a46313214ec29d055610f2121c7ff04851e0e4a387568bb7314431081810bb51dfe30b81930ad91d8662b8579189a1fd45ee862a8ebf178c30c8c5085ef0c7417b8c548ebb314c2bc804906c91d46135875105bd1d6e3f98b910c1d1d6611b86fc8eaf207449d4755934a183a3a9c7030f6e1ed23a8c833105e09aa3a4c0a5014617ea3a1c9991366) (q (ReplayFast.packedGroup 6 0x2a964f886c1145515ee2bd8c5295431aec44d888e9327264c62a49818e9e2602037cc510566093c037824a953f01c42944a9b8e1617ea4c9c993080d295e62a8abd14ad2a66159824a837f06fc25e47ef8fde246444b863495272fbc2ac8bbc860f27bc1834a918b1a315c5e68c4c951f06bc0194881853e3134601888092633cbc4ac8f2c819324c40648a8d1d4903260648ebc951b3abc7588cb11d392a2e7f18fe1076629ac62a42f98e6a0be253cc97314f12a264dc86bf04d52a1669b8b0286130c241704a83816a0bca107c213041e3192540c6f10bfd29f6633891d17f6198a53cc0df189529de5df8d1d176929d67458653189a3ae475d82151d3a180a539c2b705661f6c44744bf897e0a42538cc55162e18ea4d3c2d1134d29961d789e1134e31522ecc5d914c706e41384a5d85ae222a52dc72d1275172681390290b9240243444a59989a225c3f8862890870b7c4214a57934a1e8a2a8c1170aa12956276881e94a70bdc1b648db88c631920d3cc4b1686069a2a8c2bf0aa122667ea83951175210e0278c528f5b0a3c64b8294899b316430984cd05c91aa65e687ac8d471aa43518f031e0a3bec7778cb91dd9133e32284cf0bc51d5611b88da8db7300c62746d99896385416482ae881b315c44e88991086225c206827117121d521cec39d0db50d861ce86d886530ca41b0432386463af2498c0c91d7d1b6e49886da949f24c48484385896e408c81e438387061f1c1c28fb4943b0e0c7d8493387063eba25bc4b712650e6e820839a9157038c50e48a7897631540cc88ab114e16fa398c0e10e62312a3a5c0e10e96312a4acc959189d208e4118c58944b13ec5124a23802a288a4f2c12513c9249e3968926848708e4121425398a2188404d825300b61052520c4890932125451e8c4a939b0ef44e642a5853e0a943ec862891db050c47648c1853e0a943ec8626909b213462748279286209a414c94312b2254441482908fbb12243ee4789906a1e223acc6470eb11d7e62d88c1116a1d7a375c8bf0de61baa0e0c343038116ee62c86150b750bce00682f28c0313d430043b789920eda262c33d098a24da4d4ca470a562944427485ba15242ac2a489a88e03033442d46ed91721bb438085fe8a03192428084fe85ff0bdc17f49af85ee31144d746538d22194a51fc2b712d610f251ecb150e5e2c0a4dec8b9137928465088c50947727dc4fa826a82df05bc6274a398986316251ac27504d528b681f839a94531b0c4454a2780c618c2512c26b05ae200445b862e94471c4c3e14a21856e0ae45f682d7143f1b043934a1d81ca09a250dc6a706c91a66626869911a118be3f6862e8e571af43954a19871e0db250aca15105d285e62d864709fd28564dc88409427226c4484a118566094a507cc010c35273e32486471385255662789cf0c2d220662789550fea273c440476d8eda315a506c69305bd26f637989bc9417124422a4a0981c618ca095c0d501b609a2094cc4b025232040954a0789f6140a36bc6d70db1278e7d18faa874f278c1d38c64940b0d741be84c7042a3a72501d027140324cc81d84b693ff2e1c85549fd8f0a33cc3c34819913620624fdca811506139a46fc1d104e104ee7168e2b0276239c62548cba106422c85186e30d1e122c46584ab0bd2237c2ca49e993de2cf457e49e793de270a1d3cfcb074e3f324f2c4fb133e196a4f1cfcd1f960e8c629468d9f9633447e643998d1a0e624f0ca6b075e31522f5cc5b0bca335c2f549df967a27763618a2e8f632cd43d849db98962cf42fd49d9967a2c545844665989a078463f81de8cbb197468c866493af26fc13589f515f91e4e45c870d0f251cf639e8ded055e385c70a88e7018a38041a349d598960acc09449d38e6a1bbc45c89bc93a306ac0d782688edb1fd45e684e68ecb313c27a876d0eca0f3c4e7cd230a5d27361d78c5514d617e24e5cc511dda172c4e4cef71e19271e2ca87a992621ea24e2cb3d1895270e5838d0d15f910ce2198c548167147c05985269383313c48c82ce937f29b4537826a937b29bc38685fe876f0edc1ffc2e706661f0a195c1c5001a0d0c01f89ac826b04d409b832b07fd170678985c11dda3bda4ddc29519260a32254c4a9189526b613484d10c61207e360881f0d320b7a4d5c499167a00aa4d4c54118c9269e58a8afe9347314431084ee93430354060490b9e06242c782499d989a0a7c0ed422798a60da465f83668447088c1138c648183027c31940b58182030c1344031816a00c4136499b9262423a4cbc3190ce1265665f83f0900b05fc40249938dee09c24c8cc590b42147a3a7c54318b11d363a7874d04d5263e4a086168cf7315c33d860e931b0c6c338498b93d6196c4dc89bb0ce1262620b8cc508290bde17b8c52930f31541fa8c8507dd26160518c4a930731342bc897a930321e4001826c92ff000c218826c92f701240ec497982fa147a4bbcacf04e125b662984710eb9259611182270595199e15b86668cab2e0c32a41dd83ba258e33d8c5692c3258401580b104d922ee7db8fd71f461a1211cc8bb047231424b0cc4b02620264094481792ce205a4afcc5b046e0fda110ceaf1d620884114826c92bb1254051841089e31edc278495b83b201cc0ed494f989614dc68285dc928b060c176493d8d8614da49cc135026e) (ReplayFast.packedGroup 6 0x18925e9c80904da10c680e8431203d235e263888501c1211652f88d6907f20fc4224bcf828a21122f4cfb71f5a15f47df875d117640042f4497fa03a407c404897f033121ee52b89928def1bdc43d4bcb933e13a2452c8a5115a09c22bbc57718a52f160a4814709e217f467d883e96ff13c447686b71a0e17f25baca3b16722c22506c6b5064e283413545e9a02a2e7c8158ffd0bd127662768b748f0f316c30985e282c73c0c786415382aa1e1c0a9815f111d05560aa8163111d19be1408270834327bc4ec4095834214bc0e780948aef19bc027857696eb1b0c5a1818b142915de5ba87848327086c0c9827088e7314c0dc84730aee007c4d4442b91b610d431d403980722dfa028c29b05520a52012c051004a04544ad8673016210ac13641df92c6077a3c9c7350f252f06601884c95572aac4554bbd85360aac14a4bb39172128a5d7c7390e6a313c601816f175b267c2194bab948e09c25d2c29b05560a425d1ca5f166a2c123f5c29b0fd518c662980410c620ddc1b44b4f89763fca594c91b12321f3c5228270955715842ae871b18b12a2e36088428ffb1b040b745e9a02228b4813899b1402428484590b1213a0a24856848b0b061ff4255c5e90955281649a8d37162a297c3978b39160924d652f8b3914791f565a78b288d972a2c3ea86ca874b1f5452783a5155503865a780e114090ba65458b4f01c20ba2465c7d51195206e54587d5103523665a780e111b11eae3ea87aa92631f5449a468795161a1a366ca8b0d9912e654584b8859b03841664587951603845a789310b0d0c965a780e106491a060708b4f0d0116e60708b4f0b71166e5458b4f01c224c42cd435f81c22a2c5a7835e8ca3038432845c781c22d3c2e3437d81c22d3c1be435d81c20d72157c0e1055d131e5a784c68b472d3c07085a28d432d3c350400b969e002c7698eea89171f5424544ab8faa12aa5cfca8b1fd52e765a78ed0903f2d3c767475d95163fb2239c36d08e6314c3ae881f06d1235e4f788d6972f2ecc5d7893a97272d0c5c0c6bf14552dfe028863096fb316c3348cb50bc9119e62786fb1806295c2334b7b8d7a297250cc8db14311e7e48c879e96f32c54616873b15fd2dde020803296eb11cc1b240dd808203740194b73962a086a5b8cb43105d17e661685f891af2c54616873b11ad2db6616873b12751d7662984650eb9001e5a78a8b01c2001c343891f06bd23563ea828911a92da63a7828110f119ee4b186591a7e19ea5b2cf0f1db219fa5b0ca9103b52d7e21d887492f7314c5488bcd12f631325aec6c303161c9a5adcb3d16b327bc5804b578d862fb4447493d89322ce4209449398962cf449e407b80f609b203cc49306ad01de03c807703c105d60c58ab882bb05d40ae8636923f1a347db47d598b2439c31190e88d3b2d3c768869c8b833bf42e041d383a61f52130c91f04c23142233c61708ce198a5a8cc5514be2c5431d4b4f9d8a08e4763490f98a23bbc77d890e963b03fc3608b1c95b342748138ad8969b009c1b249f1933642824f5c9eb13e209aa5a5c82112f12d2658a8a94968f19fc5a2c6850d4f1a0c1cb404f8d4e013c626408781420ec40434b41856604ac3c84b2d84d213441e98674903f013c3c046898e7227c440f43998d120e62595c419191e106a594c0e10bea3134110813b14090976781825d1e0927261308ed71e0a3b844e44b278566037c3c84b25856606c414f80c50c8a0a62591c26b137e196a58ec4ed0fd12c6e070810f01fa385c715835c868f03846258e1511ce0d72164c34701c337ac6f682c901c2312a58ccee31dee2aba51bc6c3168628da58bc7911899029e30c80a69533028c54c4b1192663f0a586c0a1082118fe45e88bf04d514c662a85311a7618fa1a3c347055e239c70b4b07915612245594979977a34dc5dd492d92b224b43d643a198b21c4c18c897882b71c4c0ad413f827e0e8425748db88b2236a21bc099086d213e2188acf109d2c0e18c862112b92be621280990ce514ae7e5852b1f992bd67ec857d1f963f345288fab148e242c576c3291e1a3c82575cfcb13523f3221bc4370ce52b961d788ce95b7313413786390c7a088c0ed4ad99402422a568c41119a6104a531c8111401233e21d886b082e0264136437f86fe0de41b444b7962a12da44cc59711311f1e2ea8a628b871b1402f8a30896f1bec54a42e9926212dc46787c705d2170c81e432992620ca21cbc931072d0d2649883488d5724c435542f592620bd2003c931000d0d7e498835e93b31cbc4ec43f398aa09b421d82ef07e508ce4d1823318a1213e427826c95232a446294acb97da0b5c5e04ac988e23152563c2b105191c4606f87310f290fd61fa83f105de1c42562c5f30bee083a55fcc59063216f4038851e95732cf439342a78bee0a9a472c64511c9275662580a313a90ece1d98a6b18a9010e20d804308212ace22e83ab08a91b2e7d58fc50afa1acc7f686cb20021b3c80a86d720561b7451687a912692ac63968943127504be097811b0d862972317cb550c5d1fe678885c10b961fe2333c291097e199a3a7c74f118a09b2509c6bb142523964728c930329287e4f88a1e91673abc4598eb08fbf1f7c6274a519f9629447e64aaf9e1e3b5c33f4aaba106422a4c0c8c51301237e3d788df0c511e563ca89731895)))) (q (q (ReplayFast.packedGroup 6 0x30c6475871a984f15144284c219c023a2c62684c701c21f8c2bf4c1f9522281c62b4a23887e288a60ec97f1405306e1e18c06919728b4813899b1402232a60cc0e51819305e2db8eb0961b0f0c5864c15944a230e37988c294470f4c511826898273f545cf4c11809226721b8c37106c5303e30184c6981b314c19c86308d9724cc19486ca98131cd44d348c39172230a603c09f08212efe5dd8d21177d2c6e7008b1b068d30162638ee29803131c33f4bfda03a407c404884e97ef17245004bc58e062f125a2cb450d0d2fd67d68fbe909f2b544274be78cfe1a9a5f0cfd5173e3ff20c7cc4b0f6e063c2fe4bdf9d5e3ac4110828111492f7639782d297af402477d87f91e4a0d244998ef71e1a1b1c7e18f211fb20ca43ae8fab0d9a3efc40d4b659dc62d9246ac99b21b223525b2ceed13963bdc5b24b4fa012400c5a74bafa022280a5cbcf2106510cc6136838d06612df62638ee31ded02ee20d804301752dee18884108727314c023839306d101be051806e969f405436a86e70dae2bce5168aab8dba266c46ad0a12162165446a4a9b952225e21b6c36d18a52a6618882e095030c6c4f2436b98a60cd446d838f06d52866629833514312996021838c86db0db463f836a94b3029425447a58dba266c3d2893094ab42a45b490aa8f63291c3d84a1b8fea18aa2e4cfff202217245a790268383017406181c083bf198c330895903bd00ce01f803293b30ef423280d108a924b613586eb8e161baa468c27b118f312c4ec86c316862a6a430c6850d0d210e06880c50e9627a46254797877a119437f47878c4e053c4aa473f916e22e4135470d98a611941b24585989e300c2c242619e060984782407d851a01f414745f998961b0c6858b430bf21ca450a45f98e0a14f22f5ca9918a117661de84650e7d056636e84b902b1158e6268821179a29622b0c0f914a90fde1de83f68abb24946334559918e1c320cbcc2d12d224ea012c025189a065c4a88c4e832f00946268197189e1bec62b84e389c6313a27cc3bd14c9138e60183e58fea25520cbc19718ad0f4606f8476839f313444d869f09f1065e2af855d18a2316c11b83c5162a009462685590ac22f344108c4f0df6300c4a887f511a214bc3d786291436073c0cb43cd934604aa0cbc193079a0f9c5be4025804a299c5348a6b07ca315c2ae85610abe313c512827517e631620acc6cf0dad00961f28c5b18ae313c60189ef004a1cbc39a8739189613ec0a6899f13ca2f5421984b718b20ebc66d8613131905365128c4e804b00944f78c57189e300c62d8b15061a2c145d18b9917521264122814d022e267c4f28433096e316418d83af19b6138a0a6c55f0ac615842ac855d18ae00940cb83e5189e17644f78b15061a2ec41698c4b18b631643098159189e300c37d8b15047205342f585e307a2086a0acc5a118061bec5f7815912b2254414882b70bf2314c0a986bb0092223c456899c8bf3213462782710f3e1bb43308a2512c62a2c0ec415998ae313c60186fb162a15642b0856312aa17e40ac424598ae300c4d28245096d17e64b187f5053e260c629414d8472148c0a645d98e762de445a894312d22e5a1f2c55d0abe31441f28a6b12bd0f962af8563004a316c0cb8c510aee2c542fc82d307c915de39d872f07cb11dc6254197832e299c5348a6b07ca315c2ae85610abe313c62c8bf304ea289214acb7b1449065e1f2873118b6009458a8c570aba15642b085630abe17e418689ef05a62ec462580db192e031462786fb180631645f983af078210cc10d8345133e053414a895902b3313c37d85770f0205642ec414d989e300c37d8b15047224b445b88b90bd615dc4aa878104d61fcc0ac814d04e2210c0cb836507ce13aa1f2c55d0abe31441f28a6b12bd0f966288c5b0aba157c1f280db046e325c051867913463162239ce9d17b911ae0c1824a87cb1cc40128b1518960b4e4f78157967a2c12074c49918960b5c3618973094a144c38184ed108101ae0ac8784804b316c1de802480d3300c169402598b2315c2af8c5b004a15742b086130bc6179c579872f18961bfc1f38bae805b055c3cb402598b60ef462c8be715562a045ef8be118a2315c2af8c5b189e1e1c2ae85590ac2158c2c9859d07ca2564235828f052208fc430861317e6179c62980410f8207644ad81db0d8a258c0b3802d00fe05b40358069091a1bfc074802487cb157c2ae856117e62aac62d8c4f18ae1bec3c38c030c2e1fb43fa8bdf17c231442ea859d0b2615742ac85610ac62fbc13a83e50c26179c4f7861712c6314c23980410f8207641b286c50536236c51889df01b22f5a430c62f166a0f9413a89f310c20d12317c831100218ba5f9cc5b0c261c6c5f8c3450bc52f5e4c68c4a87cb0f9438684ed17ad2f9e2af855d0ab215842b1883d18b12f862ae855f12bd2f7e2b0855d0ab2157c2b1889518b12a0662d83bd17bd1c363868a8097bf1e1c6278943106a2f845ef823718b52f86628896916d92f7e3c38bdf18a2313c4a1883512d22db25efc55d0abe178c30c8c5a97bb194446b4bdb8d8228925ebcbd714491e1e3c38c5897b328943608a5c8f0f316c1de82390aba157c3c34bd789f62f52374c99f16a61ba25eac99f0dd12aae55583bd18b52aae62d8bd5047e2aaa5eac55d0abe1e1c62c4245848a) (q (ReplayFast.packedGroup 6 0x3c44792834907063e8c4998fb71f861acc32383bd0c26402462690b90f22217c05e8e150db201f453a8603042a069440f84c710023b845b2867d1c023c8457a832506be0ca43ae8fad11321b345cf90030b92405436a86e706c20e6c36e899b214242c486c893082cb312c2468c45082227bc13a80a518de2902074c97302de11644cf8c8509d102f62468119082101f63618c4d0f2203ac15b8c4f18a22ecc5f7851d09321294074870313da1d0c3ee872710720a3c03e89590586025416382710b1e05942da888d017a02fc47a88fd03bd147620880a50e5e276a22cc671083621d424c847a81bb313c1de861310d216bc18c864717de314c19a80dd18a6314422c864713b21bec5d98973066a0ef4309886909120c6426484cb18ae2c1c58a82950e5e300c64084eb16e61ffc16b8ad50a39116662b8c510c8e0cd41de83190912184c6408c1504ea2fca06ecc4b01be301c37f846308b21eac30983bd0632301c2648c4513a203723d5c71b18861fac5bb85d3068a03642f7451d82a609c2114c229046e31643098c4f189a14746348c4b01460acc3c880d501b61c4c1fd83d50df606ac4978c8b1345151626380051392088228ec649045208dc62c8c4f162a27bc634830d139e312c39a849901460acc62b861317de2a3c61a824b05ae1474640451186ba050671681411c5506460c88add031508a662c82291f6e315c7d18f19189e3b5c6348e17055e29d440f8ee113963c841948fab1d160b64064869d173a3b9435182f518a2172c7768efb1e223c941a4838312663f0c3598ef715ea1d743668c4d0a22312c26e8e9d0c06420c86c861318a227bc3d58fbf1f46314c62785cb1dda40cc84c8f191dae402485c8c71215242ac40585430a8a2e3c428897f17be3f5436784c7173e1b5c33f90030d0640541cb86e70d0a28b43438bf7168d14466348f19189e31442e58ed71dda3e8c70082c914ea207c7708e1713963c841948fab1f7e31ac5cf8c5318ae313c84c8c511e32172c74582d901922e7476b8ee51dda3bec7888f25069224cc7e182c914ea207c7708ef715ea1d7434e86a305ea0e0c35986cd1502400c80490150daa1b9c8198a2d073a31a470b90b921b20e9450085c911ae14448414b47a1721eac86c83a48f57313c58a8649139e0e4457f84990f56308246bce8b189a42a4855880b0a8a2e3c428857f0d0e0d7446b8b46951f2c544e1839115fe126439a8a4095032c544f786130c92273c1c88aff09321cd462b8a41944a1eae5408c808a2340245a786490f5508a66298c59189a323c11481ab035e288c1208c8d0632184c5208c1b18d2312a114cc5918a631342888c1f151e312c62b8c4f18a231642d78c8f0a2231346298c1f18fe27bc14f83190c262fbc1144c8d8c920f52547c3190c262a3c4bdc495183508a64b98c4f1806313402486fb162a1cbc58284991902289416b86bd0e56223c52e8779128a255403b896312f619945dd822916c602ec1d7843298ff09dc54788c31895307e629851118a219244f78c4d00920a7c62786fb162a0e4457f87350ec6307c0ec896318fe2552288cc590b5e323c74e8e8b1c020b243018c4d189e314478c8ed714ea207c77089cb1e420ca42e582d901922e747728eed1df63c4479283491f4624cc7d5857d0eba1a7435182f50706314c1ca86c70d9a324c7e28319206642643099009217243646348c4b1c2e125460d87d5191a19fc288868321520e5c2cb881b2105324e58a831918a6184c3248a4113de0e4457f866d0e6a312c5bb8c1b144609ec1358c5719032c5437d8c03133e10cc54a83af1901323e62c8c4d191e06bc1c38c691872312a647cc53070e323a648c9f713ea2892647cc6918962ddc61c4c6f91720be223ec47d18c9302608d8c0883bb076c0ee8c6e991b32341e0833305c1323662786fb0c2627445bb8a23068a18dc1fd8c8b8f5a258c6374a8f818a01245478a23047e23a25bbc0db16ed0a564b988c3180610cc4cf829499130ae414c4c8791d61e5a642ccdb152929f653e8c4e8ccf199c4ac86629907172c7774c8199b6106a63fcc0318ad31f60f0896309cd31ee4dd843d019a0d1263cce011d1631346258e1511ce03821b4c04106d1318e7778f0d155e318c4854c77985a31d64f78c3498e7293c85049d989120cd44ec4a4b9f96292c7e64c7198a61eac40d8b9f1f963f3444c839f948e0e7c1cb8bdf18021a0a637c95912a931b64a6895498431cd439c814c8fab38047458c21098e00143ea4c6b9d16313444c8c6b072e051c0a486830afe038433f4c6b98a63a2c62688991faa0e5c7e58fcd0d0626a433f813b01c12eae7e58fcd14a22eaa634cb1517b9318e3fd84c691333e8c44c8c528f0313c4254415182a21e02630cc4f11721cd43e3806b80d61e0262fc6d90592137470048bb89a2148a346cb9f0d1a22ea400c0d10a4504be400812e980f12346034435a03a407c216c42d086a319262ec3ab0596106a624c6d905920abc7008e17023e1c0242fc2071d390d2e1a5885e988f0ab414b4c45891a30e2621c1af03560c0461889d0988340ac7fe8a2d20220e7450183a4987f3c941a44c3d95ba064261dd0a90e9e42aa61cc6130a2e306c389470d98a60124386492b8c2609a41e9892a986f3ae440f437186e20d9261acbb91a7e2ed2619c0e31156) (ReplayFast.packedGroup 6 0x110462983350c8e132c26488ab0b922c543c88c570a2a14642cc85ab00fa300c151807d1672316462b8c03189a110432384cb099222ac3c882b718a60cd428285150a321c942d78599198e16ac5f78b150df61cbc14a8c510cf20aa4476804b0b5e2ce43978c4d0c8e132c26488ab0f220adc629851917de16ac2cc8515052a19e44768c5105521bec58a833518ae1c9441c8831106e0a3c4ac82a108be1e14027831f06d61abc2c880930df6315c6018bef18a61f0431886c51522025412284f281271c4c204827709fe22642f98466809725e42c6844307260dc438984ff0b6a13ac43d8ac305060cc4049824d00962822151c6fb189628c433c82ad0e26102431789d3120a282c51d897908ba236c61a843309d60a8c6148b6f157631b448645c98e1a1e2454d45b58bee17cc50c42958e5e1bec58a8c571806191c26584c911561e4415b83350b4a28c4248871308121154482845d02a60a543ff887a8b4b18bc40885b51852308c387872f167211ec476860d0d7a1eec60a88f9157a1694202879f11461ffc5c284878fe618d2220cc4f18b224d46298c4d0a32312c33c84c90b92132c0958791055a28c43898c570a2a16642d5807d0c5e09dc62983d309fe11042fb83e70be60f8424344418df62c54601843309d6267c54e8440920b300c3c882ad04ee28c441c82d7051e267c1508433096e0efc56184ff0be60f9c243c3eb18ca18cc2438107120924d6502807c8b93316403e8c4d126a1724627493580fa3164324851918a6313433c8935189519e662882b31462100438945c98c92315c26484cb0e4a2fbc31789bd0b92192462b862f1806314c49a8c4b14621c4c13b8a3b05ae23244cf8a0c8b9313842e48a3b0cf209dc3894a0d939e1bec54b8b48937b1d2c09589bd0b6a312a3e1c3c70f85212e13884050c991036425815f08191cde39b80f914190fd662a847107e9288608b80f914410e86009800f07412a065e28c4a82b708fc009815a8ebb004c00a8a828d5703e4604432b8022003c19543838d560e0a17ac2f507051ab635586ac89170bd4356437b89160dea1acc48b06b11b363ae86cc94eb1d748014a738eba4002191c323173903260648b9c86933c9c1a4481f9d76207a311c62318b129961428ada94c30cd45834797846a2cb2167c6470f2d077e16781de899f133c62d486d947621b238cc2390e31295e5308bd48aef1d2c2bb456181fe1582520c2371649279607c8b1c814f029c62d455181f21542464c11713c9230e1588a72913308e4464481194d2230a317c8b70c5d030e3778bb28067030c019467b8cf6315a2e4ca911525059e4b18166889f17244084443835e30621b8c58f1896314c1e483c7089e110c4e884bf06e2256444c4a31835e2dda33cc1af18190e5e33c8396925b2e4c49646cb9e4a3c841a486ca80d301a46274307985a0c1a2e3c5c7072d232e81590111195279e36b902b15e527662d28b211529272661689ef176924ee4b488b5127526a6125803b04a10b1e1638b18920f312c4b788c69203312c0a28b7e91f31bec601899f162a2a5247acc0314ad16a611b82b30b51235e59c842a9133013c22f47398e6a1ce4135485f966a279a341c3970d0615767818f050a0e1572427c4c70cf9201e59a8aa48fbb0f241e387ab93a213f225bcc03096d1e4e15982370f211b663c98a248d3b2cd44f789ce8cf33b5c2e3458f8c8e163a333cb3910c610aa2dacb150e5e2dd22c7c237164d12961998a98888328ec1358739160910ae5428b0485d70bac1cd435f8912201a194ca75103d0c967eb8b9e80fb01f462b43218c8e276203ec07d17de20d463b42f9835e19e20cbc835032d0b1e6418f0c80fb01f462d422986360c820c7c8eb0f810596187826c825f0c6453240e98db20b244588e0080fb08a4323807d077a03a44af40eb814a1292074c07d046e08a43238c4d18b2132c26488ab0f220ac459382a901d60adc6278c571806146428b8c5318960ef43098bef0df603a4361851d093212940528415025e093402d8c4d164e1e4462586c3056e300c6298a1707c227bc3ee872f162a1104225818f13520db2097c6c3189e2ecc05e8703120223e4481890709da1c9c41c866681d322ac2cc848910d20cd45838b150856115206ecb3d105d02f64b9812e80fb313462c822901ba0ef43238c53017a312c4f780df091a01f4628861317de059411c823f0482310c4758c870e362acc1a282750f8200e436280e9082219cc18d8a2b1462315c58a8c4f0df627bc3098c03148213ac10d8c61086e213c5698957129a293426b416584520ef43238c5900fa184c2f140e984ea313c30980a505f2290462b40bd80fa31446268c590452037462983bd17de03a411f82411866310c475871b167a0d143e086c5017a0c6c4f78a2a817b31641148c4d189e314c1de823f186609044758c430e360d143e086c504ea2c5430980bd18ad03a603e8c590452191c1de86130bc502f637d8bb3180603a203ecc59045231441de8613189e145c62b816518b208a462680dd2132313c62b8c030992132c455851718a631441de8613189a1bec5d9807d04820d144e888eb04ea2c543e086c501d101f64738c4f0df6315c60184c9099622ac84185052152145c3928e8b05b2032434e8b9d1dae3b943518f1905ea31442e58eed1df6))) (q (ReplayFast.packedGroup 6 0x34ec0a882d082f705ec62c46978d7a0b4228bc0c510490dfe12080d50f210da66488c3482f731440bd8369116a313a1bcca4316510da66288c4f0db205ee34b8c5b0e6e05ec5f783690c92191453389ef05ae30d462b43698e6e08e434b8c5b14d631340bd8bef18a2297c5338d3b13de0b5c30987c70bc61c9428b84e112f22bbc5718a910fa20e1c1bc837f06d21e3a3e8c2390c26315c2f184ff18a2313c26484cb09ea184c16b89ef047231346918a250d822a9416f8a2f042e058437d850d025619c43c883e1056e288452e887f15aa23f45b7864d0f971d9c29747c799ca19142f147c38fa205ba39bc73718ad0da6629833906d11cde62d869714ce29a416b802517de314439b8649186a32446274093a10629cc80a86d30dae024a39bcc5b0d2e297c5338c4d14d20b5c0128a6b17de31444f78c3515de2b8c62782d713de00945f78c53162a1cdc3928bbb15221324265861318061bec51282750d822a2c389834505be0dfc27f8693154a28bc10b879f0a1a04ac4d0898d0f220fac510866116de21fa3c7ca8b18720b4405e8c4a8e6f184c16b85e70bc613d46278241047e05bc42686fb04ea1b045118a2f05be28ac34982170f3e09c42868661131a0f8443f8b6316de2eea399c2b714f21e42386cee113951c067db84ed17563efc16f881b0d262372375c19908cd1ba64dc8b708db325a441a867880132cdc605897500111abe0258c5a8d2f316c0258c5688bf3bb422f8c508b4b1f6c4ed43ab818a1692075c3ab07c2106c33880eb082912b604f867286f71c0c256432f86f60cba116c003115a08b233cc94316d915de58a85771745198e58a81568caf1d2c06287948cab313c48c88b70fce1982318c6c30315087610e826c8bf3050c480439ba04e0e6a06bc0c501ad179645584bc8b93113c1cd404b804a012a0bacc4b12de2cf40ba45b5818e282a11eca1d1f85027611e809c8a8b31443ff89190a8903061e980c08b4b1d2c2d241578e5e055a2d2c9c516090e2633e82c686b31fcc22d420d86b20e220efc851041a077a2ccc84d107d157e263867f16890e7e7d18c5318260c947e58fcd073e1a12198c6191619058e19881628a8b12b4684878e8a2b272c5cb44919142228c633440f99ce17921b9c33514150c7e51883b70689012e28a8c2d00950a8e5a98a5681af0a7c0d28c8880fb0abc301404b8abe012c626851517de01f4151837301ae012c2af8c53063e090411f88eb059d0c7e626855f0b1e314402584dd05460dcc068851517de01f43c8831f0e4a0adc207431f8abe0a8c12c8c5881af035c11b8c5115f61e5206bcc4b16860a7c06888010f2219ac41c82b713de1b0c39385f9031501a67ec8a728097012c2af851518b201f41518c4f048208dc62880690e2609d44f786e90db101a611b8c5118a608fc12088eb189e18bc1de8af713a62fcc3748a348097157c03e8bef18b20a8c02580d718962d0c18f8c4f0df6151439689430dd601a448384ed194a1ba4496826b151209d412c8713156e12441fe454598b20c7c628807d0096035c6258b430abe0a8c62685450992132c4558791056e0ac4361847b0e161c144f78a148a8b0a8c62c82590abd124615b847a863f01f406b81a684b30ef42a241f1881210a206bc04b0abe145403e8c59054631340f882590e4a2fbc6278c030df6035c6158c25063e250c45a806909da255416a8bbf122e24745e18b6f13b2243206bc4c90996035c3928bef189a1e4415b82b9081d09666288c2d0b1d07c62af8c590546124428a807d03e230ac612831f189e300c37d8943116a0962248cc51077a10a2207cc4f0df6300c57d8ae915ee274c37482d70db225e450f86c112362b04383864d05be2d243b383c996de255212cc83300d2198c27689170dd209ac39b87c7080a26dc4d28a95164229f4594865483e30a8c2af804b0a2a01f462680df0f220ae415b8bef15f62ba456f8af7184630a43748c4f1806274c37d86d905ae054c4f28a1f0d820b7c0a3814912362b04383888f10f6212c25b8259076a1f2c0f887670bc6319c297840f16d6195a025cc590792157c28a807d054630b40258491189625cc2d28c4e892331441de84288793157c2488c590b5e314c19a85990b5614545f7807d0546313457d8c2d15be2c9c02580df18a21f0c3c882b7055a313c60189d30df616d41da83c911ea10cc4e8899f0f5a0b5c4ac815312aa1fcc4c945b58bc6115430388da8b23069447144679f863f6436686cf08cd157e28a8c2d1a6e01f41518c4d140a2c5462586e917461d2c3c98c2118a10f1e47589ad078e11521b9c0d118a611941b943778f3e19821b9c33506da0dcc1bb84550e021f72034cc4f117a01a22acc8b51561145628a81a11895151630985e28a33304c1928a510d0a242c35341a798961b0c4b981a68a2b1454422807c8a2b313403e85150b1e314458a89ef166a1ba46108b088a2b217c03e44679f7e29cc60990151881117e6278ed70b962f9a151c55f0545110e841869688830ebc165841682cb05943384401a02e40aa112ceaf044a3ac21b5c23d06d50e4e8588371875229521b5cc5105821002198ceef18a2318c2a28aae863f1ccc2ac42a38d3a01f214acc171d5d0a0e4e8843c849b42a44c090aa848b3abc4528eb081273ff4465404b989e31345f78c590e4a) (q (ReplayFast.packedGroup 6 0xfe066803f06f920367d18b108cdf203433782208a7b1c3c29e470d846e313c76b870c912b09ac4dc8b2290d731340d287368bd30c3c210841485230adc4b4829082b33edc7e186b302b217a2319c579066e2252048c613075e21aa045c08b012218ca3e7cbe317d21f3a4c9c057025925ae27a86689263316c1a2840e835315e420181a88e4730b4391491598ae1fd45e6821e84a30adc4b98250896b27bc25a48df979a0a9246cc9d10a451a5634a86b58d6a0b7a44cc35110a11b5680b86d50dae1b7448a89308fcf312c15b82b10fce17ea41ecc130a32291c7e5481b940212ec81348158e1e2162151c9ed0545103e62d840f09fd201618c849508390b6e36282db1455013e0278c528c23182430841a9835220f2239c2c908e51fc646c80e118991e0e626804112b51d46625872f167212a238bc26b0d7a1d4236cc95912860a3a1a0c48d156506560ca834086470c8c75780c905b23a2c7448caf1d61102619a84088603206c62641df8602077a1bec01111bd0b1e1be82c68cbb226462c462397da2d2a2b2c72d0f05096612c8c5a8ab322d436c43ab81a20eaa28ec96b0ab112c662d84b10bc511f632e8c50813b0ee404e408987860904065808880972fbc025415b801e056a1d0c3a10651114e11b805088a311f462e444d8dde0f3a00ec01d003208821a8c023003e08821a7c8210ab50d060df82b10c450cee19d835108a211341a785650e2d0cee629833517da0cec1a0844b08a2113422989f9102a316c4af86190e4a315c3f882b705660ac462580dd0d862cf418d88050d8620c441c88350e5e1472402c4e115722bec0c547f197da188c41c88350519188e5dd89c9179a2c5a28ec235051a2b1c15b88c70a39075e0eb8c4c8aeb188c2ba43ed87da31523dbc7b713f90bc63f882f088e711cc402418598961edc0c285dc932325644a3829293031ebc0e94547989611ec382854692eb312c27882710e0a17721f6c2e707d9175662786f50ba908d61598235051925762bc8226926b1d1c496cb3d02050fc621283f0924702344d0491d989a15e439b409d811a027248bca6f10bd245685890a1133628b425d902a8b0b1614627490d802e00441e986190821241e24c848d1601241661b85f50651201674e8c4d1d1217d46074449953e147a0e4c1d103920bc2184cc590c2a2012171c2e306110b1e1638b968583126459a8416816b2cd4224405d989602d4134805d025909560c082c104a91c5638a83f48ebb027c3ae41d38efe074c13849018c32257247ccc5b0c261c4c2f348f589a21e44120828289b70a7c26d48e384d210fc46f48e18e4a29dc68f88a918ad237e4908a2687df31544ca83ee8ff33b844878efd0ff10a0e14f828287cb313c4a883e48f0b1bec58a878491af1cbc46b48db875a0c5433848cb989625cc39786c313b522c624485a38632010a163c2c90d223a9461b8ee30b460b1c62748a9979a2eda411c2111045228e1938b9691433bbc2e3489989862642110c2210bea3132441c5791151110e22190ae8f0725bc3c1487f93c6119a050c0a1089d21ee25c86ce90971bc44fe45b592461932204c465081216d22c2c6f30b091e76155879c9037315c62784e30fea300c37c8535043e237a3f3c70f18a11f9637d85848fbb237c315461f8c3e01e2375c94714b515062a086e38a763192365cfab0afa3f1453986b3202a1b3436a89e6871f1ab4365425784ae0e3a325cb3d13d6040a260c64b11c21302358cc510582113a357cc590c262afa352c9ff21511a1e358826a8c231844632457398b2184c441444f98a218540c0824a874b314430a89148743194c2fa8c368713316430983a08693122422a43279dae3b841c48c4e840f192462d41f39e1a0d220efcc3104d107663928bb482f7299c5348c2d064e13820b0cbef0096314462788b50db1012e0bd8c590b421abc0258c5b0c9227bc61a8c568097314c025817b18b216844f786af0fba3164628817b0b42313c62d804b14be184c80490d914d2299c53585af13de3c642e58eed1d160b640648ed71dca3bec7888c3f189a08540748653186e3b844e58b97143a002c35283831f6e3f0c3598ef721721abc0d2903318ae300c61a8aef15c6058402586af02f631642d085af18a242648198c571dda420c4f78a69186a2bbc5718c4d11623e8c6148c23189e300c86c8a5f21721bec3f282d109f622dc4bc8a91109a31344588c4b00920a7c76b82151d1603a43298c371dc2313c2e582d901923b9477d8f1100161a9478c8c3f07063edc0d2873703b2077c108896317ae198485490ab14aa246c48e8917170e15cc5248c6682c31bec8418fa31f562bd47df86cd07261a1422f8c79040e07cc5128aa50d822a2c1bf8275131a28bc16f871302c207742f1866917e608e41f08353109a3fcc7e586ea872742641928a75202a1b5437386d7145a0e944cd8a012142113c37183930d0d1f9662586bf05be1dac4a747dd95e230d462b404b98b6012c62b47db9fb21b32049d0830d9e1b5c62b8fab0afa3efc0498a73182640547e58fcd14a240ac1d48a2d14aa2aaa3e8c6a70b96313a3e3ca9109cd077e6278fcd14a2292c59481de8d03313c34085cb0d4d1abe3578a6914ce0b5a1c9cfcb1f9a29441c9893083bf21340ef478f81a21f92357c6af18ad1cde6088c4c82a3) (ReplayFast.packedGroup 6 0x196c1688ff5071e3e8a030c23718a2312c4b9862f13a62ce412185f919221f0c3c5827100b326d44cc8b22805f2c545d1402998462c7c4e2400f801e316c03083af132a002c76b8ee50d463c64324864700523e8c2458c570e7a40cc32290b9196e0a146298731213231645f689ef108627a41868c351c02312c58a837d1042036c06a812b1fea1fe47458713076e30fc499802e801f316c03083af18b2184c4ca800b1dae3b943518f190c92191c0148fa30916315c39e90330c8a42e431e8639196e0a1462987312132004c00784cb02ba2fb44f7884313d20c3461a89c31c02312c58a837d104212647fa87f91d16233c61f8047126600bc18c8997025e0164208896501fa0202030c0290d3a316a014cc5718b61924322802914da29bc16b805b97da31d2014cc57189e00a4317900918b626540058ed71dca1a8c78c8fa30916191c39e864521721924398909918b243645f689ef186a0df441088370ff2269c61f893300b6036c06a871318b6316452585f31f463c6476b89951dca191c39e864517da315c32489ef186a0df43fc8c3f12661cc462780290c5e20dc4d38ff510423a2c309800b0d46122c4f09033217218f431c8cb704de0a146299099018a036c06a8e01005e0ffc4cb8495021a04ac20f815d00c2233c111866480b7420c62b90331896232c4b98b5b167a1c0c24988ed11ba1dc43658c79114500be62d80911dae3b844f784bb0c26402462790d91f6e3f0c35984b901262e5c19389cb01462764208892b15f20c6c0ae822101ba233c2638e170a2100a662c8c5b0c26315c31e8639196e19243228c5318a200bc2e885f3005217ac051821d02f2016c242810102222fb44f788db126e30d421d89651042011c5328353010100a662d802918b2191c62b8645196e09e4324825318961cc45f689ef16b62cf461a882118f2032c0bb425398b600a4323873d0c8a42e465b82790c921cc44ca90d91e32094c70080cb13de312c62b8c5917da2d6c59e81771869094e62588e71c2a40240058ed71dca1a8c7d1848b0d220b3448287f9064e30fc5cb893304a62c545ad42539896420c62b903321321b2c85490ab10161a945ad8b3d0d862e3c5c68b0f163e25f20bbc771095202940bb89a30fc20b5a017cc530052314462c8c5b0c2640244ca800b1dae3b943518f191f46122c32389e12106315c39e86912066191485c863d0c7232dc13c826f0c920a1462787312132436452588f90e4a094c49c80cb006a03541fe8e9d0bd2312c28d850b02f23a944738b3d082a42a413689050f02259402387f9064e30fc5cb89330d96300c53d810307ba0f643b689f9005e31f2014cc5918b6184c804899500163b5c77286a31e323e8c245908318ae191c39e86912066191485c8cb704f21924398909921b209d401480db004e03346258e151c02239c16689050ff230fc49985b11f463b5c77287f9187e24cc625900900161a8c245908318ae40cc85c8649189e42641eb8bed13de2d6c59e86c3186a2c3c58f882118f20c9c5cb83f30d9516c652585b10f020c9c5cb86cb162a2d6a3c0ccb70c9219144438c7915c223822d8cc4b215242ac405850b171e092c59e878084a716c428d825287e742a4855880b0d4a28a21ebc4f518ae0f9c1688a7b07d20d943f68b550f8d087606d80d514b1043662c8af907fe265c18c812b083e0f7c1eb810d0822147c0ae80fd0ba60fcc097821d1485296662885eb014605fc4954a579df63c42525cc5b0c260ebc2f34a49970a2e2c63347698ed21ed2514cb8f171a25f6279896712fa319a270cbed13de27a448b84e1111329b416b488798a2315c26187251c2a380463c847310422f34158844f12f2029444488870bf526f662d83af11f11fbe3ff87ee8a3326f428c46b798b608dc4f3432d989625cc19643cd967225cc38784f10d6e1ed202dcc97079900ee01d805b082d10865f68a28843b10844b2821c948f120c20f8b2a8cdf22cc3374a43808e020251ecaeb1825289e09e8a26946b30b45ac4a3398b60964500861318aa178c58a83b30855289e0a18bce827f121409f410d821a044456845eb98a218642f54a1b94b2092a50cc16118a9282e1d983af1415283662b80a7189e13d450d4a0b947a3152504c4b318b51e0605287809403316c30984b093ff316c4af8cd709611c76188871c93fb038c07288ab05ce077a4fbc6ef07c927b61fb8c5a8423011c10881da8cb32a442bc89788337315c5aa819b0cb1279e62d8615096107c60f88c5a93cb13c43a849d98226040470b8e2b0fe11c8e5f28bc312f118b64f787228c1b312c3de8b310c1918963128d170c5927165808d3d15fd21963fa88648f1b1e3462549398e2600d4227490b93de040a375c82b0dd502b6056802904d1097612e85c5121524d662a843b07dd05d636181748c6730b44f7893485bf27dc16f4585898618ca29fcc4f1282161209ac1350a7214fc49c4929989625bc3a385a48b6f3ac47578f031e0a098449485b687e3315404783f08143028462847158e2a076a3fbc7f718b126f648f8c1293732684353483d982620f47e649a184c22682123ca2b048e28ca365cc551fea12ec36545bd98b2167c26185bc8967184c25941b5836a0d0c3e049a18b96242c628800304ba09b24cac0c906460b643488e9d18be3a221bec8210651))))) (q (q (q (ReplayFast.packedGroup 6 0x85c3618b3d0ea609c213ecc5909861c94316416382c62e5a13cc34509923162137c11915a1094e78c870d172d085e06e8bed042e277a115c0af016e106a111cea5186d08763128c5684331c945db84c318b105de62a82cb130d057658a8735109501be0378c5082b30abc3978e16825f316c1da8a16822f23ec47f888a82270cf417041118c860fda086c9690ead04062668bb681fb08dc2c840d598ca111c2a08c58815b106c20a80ad0ce2116462540ad89321d24628409385520ad463240618456227c626403598b216bc1c4400f801e31344108c57179a00d403087250969018601a8c59189e003c626895118ae316c3fa8821179a1a64525806109f61bbc1e782391402191401b406198ae2f3441084b4806f2fb44f78bb8806b313c0078c4d18b2315c3fa895110421a6410c8c5b0c26192401a8c59001e316c6268c57179a1c942618622806b292c25886b709ea08e462883cf0ada1bbc3cf84fb1229003e62d83af001d009e5f6868909f60d3a007c73d0d22003c6298c4f0e62316462d80930be617dc01b8027006e003c62d8c59006a13245004035806e1cf4348800f18b626540058ed71dca1a8c62787312132316478c8035189e315c4e9862f006e316c0078c5900c209d404080d50e26280201acc511dde1adc21784cb168222ac2688c4b1c2a38044738b39140a0b344438ff5120a19fc19387f9172e30fc50e8383006a40cc85c908318ae43640a587df10161a9c7d6857d1f8a29cc35984b90daa3ff40708fa2806b312c5028ff5206642e462d8c510c2a420c86c803518961c9462b80fd020100d67fe8035140a3fd4819908318ae05140a488dd1f463eac2be8fc5021900d62788751014a1c1413885f9056e3e8c1258fab0a1615f47e290a90219009e3098a010e4a132c26488ab025613446258e151c02239c166890502223fd458a83e707c20fa408983e10996184c18c898910de00d42158713015a09d401383d682272fb44f7815701ba299c534831b05ae105432c80350e2602b45a6411198b626540058ed71dca1a8c3fc8f191896239c8198c59096642e450087250976184c804908318ae4364088811318b20c6476b8ee11c023854500872518b6184c62b8c4f13960c9c5238c7908e62f340d281810b5e0ac45de8a0d0a42187c371411382263e8a088cc3f0706312c81990b918ae43647db8bed13de0d3c4ef8c79064e2e5c50e8fc30d660444528887e8223436485c903302223e8a089cc4b213231641c790a92156202c2858b8f09e2124c59e82b712e6286a088cb971f5630fc1c189331f861acc8418c572132119c1c783711f95043653986b309721b52080c1491f463eac5f689ef175613844db8029182630a451b85970ad6291434140fd9896239c7008e151dde13c43a880a50e0a091413885f9056e3e8c2278fab17da27bc0708e9d069e3a2c2e340e18b2e1462040c117189625cc4368b39102901866278c5b18ae274c648862f006e024c0078c59137e02043f9806101b603543898a008103315c627862f13a6324451284fb00b200dc0408c57189e18bc4e98c91144a13ec02c8037001e316c3988c59079a312c06d80d50e262802040c2710e0e020462d800f18b2036c06a8713140102064f28c4a80c31cc462d8c4b0c262ce438784b10ea2132c3b288ab160900de04984f518ae314c627873118b2316c11b823f18a200dc4e98061189e08dc62889d3192208e4426873100020edc0b782d70d820b7c5f68711166a1a4c40389b70f3e09c438385d508fa1ddc5548b0480c30d1409587c304ea2d4c030403798ae08e404984f518b608dc628884d0b9e175c01b823f21061cf46298c4f18b23c644fe90330102004418a83b7098a42e407086ef07ca0ca43868b9701fa3c646278c510b96316c4ca8ed71dca3bb477d8f11187e287474584bb2012002c3518383001e314c62c90d9018a19c470083e11fea040470b810d08be1f544ec8b1b082104367db8fc30d66426462c8fad02b2119c8548c27215503f662587091195038662c8c530102131485c8c5b076e3edc18a80010126175c11f89fd206640244ca800b1dae3b943518c4f046e31442e58eed1df63c4478c8c3f0706315c11c84f5109a173c841873d001e1cc484c90d902de0b5c2b086c105be3e8c745832912663b843868fc31dee2e5c3598af51f561b347df810d072605242ea86850afe1de422f8e0118f203844ec80fd1c2d043607f87008203043c089892a81fb043c208408198a6316c04985d718b208fc4fe84bb132a002c76b8ee50d46313c11b8c511e32315c11c84f5109a09cc13e90830e7a1a440078731068a23d409582751c02312c70a88e712e60b3454089050e1a02046258c510e12232a040cc910f8613ec0408585167a20bc4d9883e8103312c13a909921b22cf40404093801e316c62c840f046e08fc6288a4b099204ac62580930e12232a049cc5b0e62313c62b800f18b2103c5258725099208fc09580370e2609d403084bb046e314462589731502402439e86911c2a09cc47a8e0111ce0b34482870d1dae22ac81984c3217226540058ee50d46172c7768efb1e223c6411c90832132436464887c3167a23b404088dd109a300c7fa838f1f4502068048c51189625cc8198c4f0b963bb477d8f1111da23741388999136642e46278c510c5e) (q (ReplayFast.packedGroup 6 0x3bb447784791df623c47828f1080af1d6462840379e32313c616813118b600dc39d82371282126459a8b3d1896273430c80c5079622d408640378e76250440e893b1dde3bec7888f031e0a141c492803702e6316c11b8a411d120b641c4805718ad05ce62589290d8615944b781730a6e22f43b889eb08d900de344881d0e7618b401b89ef146a2f1c5e88afd161e319c10289710c7e19e21ffc2af0d210ff6157851d1c2d0fde35f855087431a441d083890dfa3a22098cc511dda172c52b408f8262023c07d425d84c20074459825c87df002c3518ed71dc90fb60058ee70d450eb61d6871c87cf1c4c38d43dd96ce42aa1ebc5b907ad0f667db8fbf071d0f5e3e888a0879b04ec0a085c50afd0f2e6288c4b01460acc0378960878f18741ab410f821e316a1d9cbf118b50e9662786f909c50e4e7578eb1003a22b452a438f8d1a304a1a5cc5b077a190c334432593c2316a189c74b0e760a32185cc5b077a285a152c63f0a7d0a666098325123e1a12133cac907d9098e62587410e121692020c2690082238a10bc0c906460b643488e9d01d23a22105c6930d6902ce0c18097947215ca03dcaa11a32284a02bca41189a239440e81bd056219140628299179a0a9444f82b1037a31642d081810986185435883a5041616ec059809700ae01ea0e3ce2d1c5604ec3e68aea826f4074566901e824b17842eb83ee821f130c4f340c78636037205ecc510c2a13ba002c0051d162544627400587420abc1648e151c021dbc3b18779000a031c62d810f189a313c4a18c5f0b1e191c62880bd189a0abc70a8647059238041a58125047e10246294125855e38544a182c91c020d2c32380c711d2102462940bd824a313432382c91c0208fc1208137055e38542c78c510d8625cc62f800117da27bc05e872b04d61c2459e87b4826f09a447a8c4911d6314a092c6d910722fb4036411b89da1ba2087c951189d04260d28444813b25cc09b4005800a316a030c1b1097d00161d082af1c2a0b640028c371d4a3a741648e0100c2313426e8943189d01864a88c4e800b018404e83a11d6207547578c55059238043b1876f0efa1dd41578e1512b217d43f187fb115e313410a8109038e125408d83b307820f0c2158b3f0f4e2cbc10b8021024a098c1578e15165e1e9c59f82c91c021dd408485f5189a3ac475788af0ff6075462a876f004200140928295021e315462787030f3e1732087c93d0232043c1418949062617c42da4263852a314405184e50c761934133826318cd085e2fa8c4d1d623abc45781d518aa1df43ba8bdf0436099c6338bfb189d071e06e863317ba2fb45ad81fb14d2192416b875500da314208dc2af1c2a0b2470087630bea313408d8021052a04944808c5112e604de3618b3d0ea5049618d830b01bb27bc06e411b855e385408485f5189a08845ef809902161254208831918b1042e4f782168213184c62c4061813a0e841648e01055e385416c8959075e313c4a88943189a317c0628e9d1d4a30dc7578eb1003a0d4411280610876314c23880490542046c1648e01055e385408481370216184420b411b81f6023c110809118b1027604e8951189d02761d082c91c021df446b8a6d140a315462d82d90ec6046c59c8779055e38544ac8c4d10da03fc1c78649160227e4629804908e2315c09284dd018a3a747528c371d5e313c5128c510566027421e8283038e0f2a1c7c3a1059238043bc877d11ae29b408d886d12b20e3c4a18c4e871f03fc62d83a1059238041578e150eaa313c6288a2518ad04964a18c4e823729bc092811b055e0b2470b8e010efa199a1c4ce9d0bea088a1bec7f9187d0dc63de8b330bb90d4e4908ac6849f164c2ce8c64813711cc33f403b98a2026c01d824e842308446264313927e25246334311802e004462d84c907a902e605c8552854f02ec29442a1854218e42c582a6850b0ebc1348345124509e635986c7123e3f0a115c61315c9010e0218e15055e0ca41298c4b12de0a12021c04318b1056613483d316f5047e24a80a306222432021c043046e3142025c2c90c05010e08f8c4d035e010c08f8c4d068a27bc13f825306520abc70b800110722fb436181a50a26153459e86c312e6012a036c6c312e62cf44f7804b8ea61c9a021c11f00da09e474582d9189a08dc12089d1035e09fc0d28c4f04a63a7419488391d4a0abc1648c371c2e38040ac837100860efc0428a1880872fbc1a8801d0626010c62880011672274c38783530d7a289462b40438c261254467804318aa0884115804a86e308dc62882af1c2e25cc1b8818308410dc618986130a3d0d4e4b985130f6a1dac436411f823e313a193c70f16861ed2154cc2d16b5047e08f823718a1047e1548cb7059238041578e17189a0c9c1a98943023d0d4e15482c91c020c9c1578e17189a047c3968239032d047e063823f04820a7c21e8121023e314c2328049078d0c9e62982a9055e385c4b98159167a0b2436187530ab2094c74582d9189a317c74e8ea5186e091470080c5053e10f408c812113de090411f821700660d1449583b7005e3152170c613059619c2154c32904a608dc6288969050b20d411c8679189d09f65258c5484f309e42ef8e8b05b2313413e8253046e0ca462882af01d227bc70b8e151d3a25cc7528c370fc61fec6298a3102b2) (ReplayFast.packedGroup 6 0x39e21f8122819f0a9c62c4011802a0042060c0cf01cd01960328c5a801b003406044198a56315a1bdc37b18a10d361d7841881ff03fc25942db87820b6a040c0f901fe020202ac34d00a902f605e8c5086fb0cfc1be43ad86660eb201fc00d007d0cfe164833e8b430ea4629455f95d6157a166c2cd186d15f625c86d08aa328f47fe45438a862e3c46285508a5726945c7860e86d731440c0836a864f1a9c1c98c00837b1ae43dc832682cb05940de8c590986316a257c69f03a5048e1d68122837b06f42958c5718b615f462a86fb18b2184c61689cd0ebe12ba2becc5318b6315c0de87f5128214ac0b283af0ebe316413e84c50c2628040328617068a09043778275035213ec2be45338dde13ea0dec16518b21684626852b037a316c3098c530af215a4616833d068627341d9452b82ca191462d42fb8d4a14ac17d8532854f09b418782a68bbb121457c45cf8a2a3b5c77045cd8d4a14ac26b4513980e09a21c6c01915d62eac00f883309ea24d212bc25707190eee80483ba8813122419a8ab287771b9c12d901484bf402436986cf202a12ec7f9844684b710242898444826f0eec09b85ce82cb316c2e6864901d2315a073c0e704b6097c0b245cd985a173462d82370c3227342f187250c591756352852b18cd173e24888a68b9b30b462889430e76171e41a893a8b8b2d8463e438f9f5a3efc1c7402398aa313402487148043008c010851c8b7704f40a18baa829705240a58baa8033006400d851c8b6b3e8c223439998aa3fd425d83988a6742a485586a511ba2e34299437b92360dea2d8ca2d0b4f43643d245a3898606a22cbc3b70245163e30585ee8b0b292413844b18e4a12c22becc4d12821fd43bf857c831f063c389457d98ae31344158bcd0fea24543ee40e18d4e0382020c3b700810196032815a8ae7213c1f6456f85323ff2266cea5099915b63cf856f04e11546428855084bb2bb412e83ec888f3eac223456b980a213a2b3c5970531111e1fe84468acb126424689c28827316c30984c30cd102de2018568815f02bc05b841287b30f647fe456192ba314a2adc7251072159c5da455386e21a9c7d18c5310c222640034373876a11741b9455193422d12058c499167a2cd44c280b089ff117c60284ff0276088220cc6090be6179a1f7cfab07dd104e2098cd7083109f627a8c0304f9153612089108a83012c60086a71f6e21840e380068a7f3eb42cb452594d6178a290cc590a42339c292453786e2300409d82948a5742a45c690aa8a53184c2d1451d8a56314a28dc7db0a26107a28cc2c907123a2a22fce9d08bd111e03484470a27247c7df45119152315a091c03f04d100ae62580a30055017e625805f0245142e4ac8941051d141e15b896f051901560e2805489ff3014442833e89df0c9450444ed8fea315a099cc4b0266264a164c2c9186e207c546804a87db3b5c6278aed07da172c7778c0089cb178c62b87250ab5138627a84fe899b30dc46982ae898f3004469837080e724740398982896b25643ec852e8477184c18c897a817b08ec05e44b381f227ac5c044af8cd2313c27a87f5131d122e62d86450d6d11e624c8b3504550de61bc879e87470e8c2574473893224aa170cc5b075e0b842fb866888df313c37d8c0307c9119e4f7885c82eb312c3a38174855f0abc61b881f151a01f222fc3ff1d4a207c1c48e8b00f9116619f8c050bea3a2a02bc6a100ad035e1d083cb0d4604c406b408587420f2c351890f01ad004600882f7010a13a427a88f8859b0ffc16644479fb629ca222cfdb14e9107e7ed86cc88133f6453a4279943a09e21feca1d1f890fde499827887df24cc7e243ed9e1e2e5a191c3231dc90f9e1918ee680170c8c00540c981923b921e5c0c91dcd0e86064800a86fb1fc433e43718fe219fa19fc7f11dc50b26164865286530b2434842af855e194a02cc05904d501b6397806c85b700541f3406380c60b6a167c9eb11290aa63f28c4e85430dc4625409d8e5e027210bcc5101462842088c11118b5081e1de8a0a840b0ae43f3403f867200fa0cfc46f054105d60ba8c4a832f2fb44ef40578d46015a030c29f00c1043610b8f1907da3b9c17a8c3f1dae1fe206bcc3f05e9015e1be82f4806f12541e54005806e313474582d90192035c627805709163c6435680371d160b6406488b51dae3b943fc8329055e385c002872d032d035e6288eef07de122c3568f19189e035c74582d901923b5c77240d7921e3bec1948f11055e16dc70b8e15186e3a9474e80d71482316a06bc72d12de20d462d82370eb2035c15482070c5a19e44f7877b13d2067c10288bf0e2d03a641a805a80af00dc74582d90192002c3518ed71dc900de02b8037189e04344ca8c5a80af00dc064869106463a7416c8e89189e0b3c074881d07fa015c62d42cf932a316a074c64f185a03a2086c0c90d220abc70b83231d3a0b647448e15021a316c4b78689046e290406b862d040e233437582050c7d04362ac8c50806f002c76b8ee50d46122c3568f190ff200dc0868c2d1e3104360868c5a82e727cc1fb410d90560434167864702e50b3e0988c4e821b04343238c51046e313c1d082af1c2e20ac49388bf117a169c39289ec821b0cfc167810c82e708dc62783fd074104364158647128e312c70a872d167a1c6415783a118a2))) (q (ReplayFast.packedGroup 6 0xfc454885811f6e0b2c0bb8b3d024a0fd417b82ef06aa0d6c16e8665043a17144d680531f961d3c5ff8bf90d8a080c0fe8c3b04da148403a831b01aa018c123828710ee2fa43e78c6720660b540f1853d0265050e85c816500ba313426e829f01fa314400a8c531f4607240fa8143028a081a0fac1c902ca3c6402e8c4d053e03f474584dd1c2a0abc62a8c590c263b5c77085151f560ebc0328a010482039c7db8fbf1fea03e41e58131187e035c13c84b90976111c36884710472292c2fb8c5704fa0d348419099034a005411482bb055609cc1d38c131ffa10041b081f511ba1b74153820d0246165485889f1145a40cc47588770f3a2b142c0886a8453059402e8c4d053e31540d2800f0879081e59e872f107d000e0018c4d053e03f46288c590c260ebc0d284dd087a31ec3a587d7062a215c03b8b5e83eb3144626828112360dec37a81830cc2258c33281ed104507260b2805d189a0a7c07e8c5112e600520e0cc230391068600c8bfd0b6101e62d98078818719bc11140a186fa2bb202ec0a1002a2cf410389ef002a2cf40618c5901420704309805d0e4a178c323872f020501764f781650186017447280a117da29da02ec05d038229ac00a80a1034101760618c59002a0704050805d0c261c942f18647167a27bc397810280bb314462b81c1002a204405080c318b2184c3fa8c03179a0174322856d057e15c202ecbcd18061fd40b2831100ca2824268856d0a6a245402e866b057e22dc30440a18186316430981650c920c4411482b103ea26ec0dd892107a60ecc050872506a508a6114816518b2192400a81c118a2127c30980c30e4a0fec2f182590a4a0c441e1892113760adc15c8c57172a2e9c5cd8725102234dc6148c2318b2184c3fa8b5516a613ec12d886304ea0f4c01a8b3d05a61afc07f819105be17ec517831b041209c41bc84d90eb62e4453f871f09c623f44238486893f314462b8bcd0382300c3fa81650c92030c62c831106a60f0c49089bb05720adc1de8a6b002a204469b8c29184608a459e856d0a6a24543b682bf093e09ec431825b04d60b4c3cf86bf161629fc29781911296161224fc4d11176142c18043538382005440880c318b21924188861302ca1404032876d09a2315c4cf866b179a0afc4ac829f060108a60e080c318b2184c00a83af18ae1fd46018bcd0ada08a4324864706a62d544318b3d12150d4e62b8bcd0382300c3fa801513f61db453d89ef0cd908a60b28c5718060c4403284b109a21db43358a8711023144043835280f30aec03c41d38f520a120e0cc590382315c2618bcd0e4a188a0e0cc57018631541d78c590c26178c32286490269030e0618c5682e723ac43b4171996e40cc36b86dd054e08340918595216227c451687c9140a4022061c0c3046e11bc62840c3979a030c62c87250986188a07cc2d907fe3a2426e8e148187208407c8c5518ae0704061801513de316465b8c5716a62d54431827d0fea0ebc11c861309f6179c308814903a5030e11b8c5118b209f4061817107c9030e00a82370186314207ccc5318aa316400a8241047e165c085801518b2315c13e81c10fea2f34307817316a626bc4d8849f01f2315462c823f0482165c00a8c5703822d4c5aa823718a2030c4df822901b905ce62b817309f50706629882118b2315c13e87f5179a18ac48a81c118ae2f3431141c1847208dc6288241047e32dc2d181c083a725440e9461184ea1a541d988790fad18264ac829f13010a1650482850c0f42e42ca45e79476096a2efc647100115b662b8b530d3514e65d890b88a23160c14244bd846e3144040816e86d7420c40142a998b2181c33480d309b10a161448608840b2d0c3a286bf0409099e392851084b7218c34341f988ca23ac22a41f5836e08fc4dd41c99626254c50741c1989a25440e487af0ad9005662b816518960054322864909ba04d46264133847a3eac12f8fbf0dae304c36e83bb0bbd005600a8c56825b278c12d40f78a36278a00ac1651896137406282b901ee00544dd8239189a10f44ac82a881ef0594625801518b2031415c81b701ee09041b5829311020b7400640f782ca06ec0db8c4b09ba313400a8c590e260f4c4af846f18a103d61538a030bcd00560b28c4b002a316432280c50f8a315462981c1098a0d1202eca3b0d5100566258c5500ba059426e8c4d18ae031400a84bd185e04d202ec1651896137462b8c4d00ba30bc09a405d82ca312c26e82b9018a04b421e8c5518b2184c1d78133053a314462b89bb00ca16b411c824101ea017426483150fae03dc33882e10a7210ea07bc00101ee25646268bcd0fea31544e98c5304ce0afc1e78773118104d6410805a825b315400ac1bb036e316462582b9018a184c142801509920c544de87d70bee07d40968135092e18f43e941f583ea07e428f45ad892e16b22f3cc730bcd182e091832e8bc30a9c2f04609824608322f7c43f20221b5c25585ee859b0abc46982cc8c071b3c03486d70f9217be36e8a2d11a916c636787c90dae16c22f4c2a70bcf42c42f0c5e10419177e1538a2d0bbe08322f0c5950245177e4e381228b373e8c1fb42e98b3640a41744385a04e0e12295ca4f214512ce4cd86de8957405c816443fa02a1b4a1d0c3a10d45002e00586a2854f43643474289a1b20a22091d0d90955) (q (ReplayFast.packedGroup 6 0x402425d87c8845338046258e1511ce0dc20f2d009073104960f18a2d21321a2c0f28c730976420c09242138146188412a41ef9c0207ba07ec32905920f2c19f85c1187e111c03480fd058d07be05081ef0ae507b67778e01059238541a3833f03d908461d884ac841f184c04f8804840b1c4c50042038d4e16dc1cb41ff989602044df88d6814315cc2fa85b71d1602820feced70ff107d680484bb05d507be7168e2b02761f3414a41ed9dee058a0f5c5f30b1d07a638989e683cf078c5168c5921321b7484181d283cb1a2c40d41e3897610020f0c4bb0da1076e37b8c54834304cc2dd8ff318aa40240998447034103d651686d1073a1b7407a41d7825611da0e4c485088106f66288181056218544d441a99c2e0dc20c2c2e90b0e3fcc25d838482fb31547fa84bb0c05017e06d805e82ef03241d041738472103a0b8c6a70a7d05ae06f837282b73a747008c4d1d16012c076414394be217a09fd08b0a56426409240ff94be2c54502842b18961d2c3c940ed9802221407640fd8042052c5ef40f9871e3ff2079cbed104201ea078c3c3122103b67008c010fc60dc429b81490afd034e1658469027d02ee04e8e1681731cbc4b981bc80f32f3423a40079f46001a03bcb5d1895019e84c86e080c7312c361872f167a018a032c06d1c2d018e62581850f6d01764b9846080a70ca428c40038006316a01fc3230261008e2478641078d005611e80f6800727bc629802302ca0174626829f034a005400182b10eb203f421e86490e962cf4081400382ca0174626802300a6192401f8015034a2cf4081829f0e96136c00181ef18ae300c6288811189a012439281db0b8a16344cf8aca80a70174626805302ca0694001829f18b213240f78c7a80a7017462681a50046315c6018c510092000c392829f03c21714033899f002a059402e8c4d034a008c408800318b2132403188bb04ea05ba01fc02302ca017462681a50092000c392829f09ba005432380d10f1e177c11c823f048200fc0f5818f18b100fe6288a3f18ae300c2e289a50289000e4f780030c8e19240118015167a1cbc081400393de0594629800300ba313401f829f034a316401a8613063216bc1e9805300f219a41d982e50552112419984a500ca31342c5835b0c0218140b581670cca079c1078483071501960f487368007059402e8c4d034a005459e80f301a2008c3a581031852308c81980cd18ae300c14f80fd18a2204478c80f91d16137470a82af01ae0f2c0988c3f1f460fdc62c90990c26000c1e083af07a631ec7f9827b02fa056c25c8ed712c63b8428a844700ca42e45d0865d17320c6c2b680ba80cb0aac15d8b3d2106315c6298c4d017216342c585810ada10d413586bf040a253c80482fb0b61000e032805d189a314c00185810b16316430985e302ca03cc14f8049034a03341d987d700ee19a406984dd01fa08e400a802318ae300c628800f0c0218142ab84f7028902ee07f826a8173314c62681a503de1cda032c05d189a059414f80fd002a25cc628400380ba316430985e318a631340b280f300ca0a7c02481a5019a0ecc3eb80770cd2034c26e80fd062a00041398015167a03440118c5718a2204410881d702ce05b40b4816b093a15543028973017631340d28c530e6e084c14f8211009201dc0698c5708e20fa4001836316d202e205dc60101da03c424d84bd017503ce7db8fa300ba31340b281a50a46010c78c80f91d16137470a82af053e03f406b83cb026230fc1fb8b1101ee08fc26d801518a2008c62b8c0318a6204402480f307a609d427d81ef0b8a267c51240f3989a0694291823f18a6090462c81a92172184c0218239053e03f46288a3f09b6420c62b8fa309ba19a40798c590c2619a46268049053e069423288eb02e605dc0ed858b0b02050c3ce40f3839216042c5909904720aec51f829d086a078c62c86130cd2426415d80f30be6216c7f984470da205c20f1c3a703c642a48558b8f0289078e7db8b111f563efc609812d0da205c20e4cc57189a012414f81a50e6e256c0eb821303da07940b3852702d2034c2aa84f7028905de0f681eb03ca1fdc4d64145967a1cbc2cc41438552034c18a883b135904963688a030dae039e84586e1213a42cc2f040d593e201d685c85e8807b25cc2d2402393de0174626803d034a0a7c03a85d10e4a19143248c55075e314c0118a910a0501d60b2805d00ea00f465b8c55001e316430982e5189a0a7c0d281ff052d01d60b2805d18a63e8c0028c4d1f6e31547fa80f91d16137470a82af07963c6476b87f9187e166c25c800f02ca3c6402e8e8b189a137470a82af01f20f2c01e8cb718aa3b5c3fc8c3f16220d348418c570c8e40cc32290b90c7218f4324909909763fd414f81a5002a0a7414b83a7056e0ac40348c510b9e1b447d586d71f7e304c7fe8401145a27c437082a7065e048c2ca90b1215242ac4058b8f040d00f64f7803c80c7134427e4053834a039c1d6803f019613f201ec03d00ba313462a8c590c260ebc0328a090482168c629403d9fea059478c80f900ba3a2c62684dd1c2a0abc1e5829f01fa04c461f80d718aa31643098ed71dc2145413c84b92106315c1d7806518a242640d280152172050c39284c911ea22ec26884fd056e0aec15582390482175c01e8c531f46067c23880230b2e) (ReplayFast.packedGroup 6 0x1fe46268c590c26313c37d802b1fe642645f6855905ae3c6402b8c3f18ae300c6108a2504ea1b041058fa307ee12e401d82390086090411f83450e3e1c4c18a8671210600e417b89a500de077c089879f1f6e40cc3308b6b215642e40d0403b98aa29a45338a2504ea300c2ac8f1905ae29ac58a8613062213bc29290b906d21c94265871321062bc45718bbb16820dfc11d9033145614545108fb7131a06841ee81da8073315458a853103b625da003cc4f18aa001c6018c56800f38041948ed701923a2c16487f9189e001c0b28f19187e015c62d8c4d05720dfc0d28c5518a62c5437d802b1fe63164219863b063a086c62b899f1f460fdc25c8039008608fc0378fb7184201ac41380db02560b6c19e90b9189e3e8c62a804d162a1bec10d863b057200ac84c806b129a255c41380df206610ac2e69083034100e618987ad12b201aa003cc55189e001c6018c56800f38041948ed701923a2c16487f9005601346298c5b189e156478c8c3f00ae3a740258bed13de315458a8c4d2012172c37d8ff3213210cc31d831d0436050c11c8043046e090411f82791dda058425c8c57133e18bc38f8fa30e7215fc2238fab00d625644a68957007238041948ed701923a2c16487f9005601346298c5b189e156478c8c3f0286010c7f985cb18aa2c5474e86fb0436090411b8eed18ae3e8c7d583fd00ae09e425c825f04721c7c2bf862f0866267c39c804b189a402484c8c5909861c4c84190b904ea28c40b78fb709461bb47df839f1c2e09145d583bb1ffa001c1b090110b9206144f880e6807300e41e083bd09f20f4c4e8812b2066055c2158c2904ea28c41488e170b9a064c0b78fb70aa61f243768fbf073e3ffc345827101ea14e40a94039989e3154015804d18a6316c58a86fb0c76086c7f98ed70b9627bc74e85591e320c740a18043048208fc11b8eed02c2315c3178433133e1ce40358957129a380419480c91d160b243fc8c3f1f463eac1fe844704721c7c02b82790972012c6269009213200ec4ac8c4d18b2316c3098c5303be123406f88eb035e1f0441484370fd61bfc01c82bd022a118c067841702f61e0a01dd03302ae0c342158e171852173407680e107763ff4808819301ea00ec85c419398b2184c4bf81990b7e1abc2248a4d06361e620bdc5810859050e62a804d18a6316c58a8c4f0df6086c18e863b086638041948ed701923a2c16487f90056156478c8c3f00ae3a740258ee1189a172c7f98c57133e18bc7d1873907ee12e403589590f5a06c40d581af21720f4c7d18c5906223c643098c552132178c84184cb16823bb428a8fab04be0ff40bd90830bc63e8c62c831120123fcc62a9099091a0aac21b8fb71f7e0e7c1dd8ffd06c240440a186dd050a42c44f8839b0b9240742188ad517be157a0bdd0330856126421b8143034205e47db406b962a313c37d89550f0a01ac1ac4179847601ba0a1d0a9049a142456a841a809b3154015804d08de315a026cc5514be313c62a804d1806315a07fc6c5016901366278c5501fe316c5f6802b0df6013411c814312321ffc12186550372198415b8959104e06b44148291068a20e400088910d82274c1354143989e315437d802b18ae0a8c3178b1513a627bc39c8407029a0b5c105406f9462288a026cc55009a03fc62d8c4d0f26313c0158791056e0ae403787ff0a8a22e462b8bed05462f62037c04d189a315407f879105720adc6278bed00561bec62b82a30c5e2c544e98739080e0b5c0a9404d908a315201dc1b10af202da015cc5518b600ec4f7802b0c8e19243558c5918a208dc322861500de085c62786fb009a299c16b805b18ad013662a8b150c8e192423680a30566316430a830d139e15943a589ab13aa013413684d509d6315a015cc5118b600ac11b82b318b2028c1198311168231340eb81b30c2a31545f689ef028629ac27784e48287314462d802b046e0acc62c80a304660c445a08c4d03ae06cc2f581830bb62fb4509812b1322315462786fb162a315c6268c4f18aa300c3fa8563032614ba01dc03b189d03fe06f873113de00ba058c951162a073a01dcc5518b600ec62a8c5118b600ac11b82b3016231546288c5b005608dc1598b2707a2037c62681b31322297c58a82c718ad02c652f8b15166a27bc21580ff0aee1d2c62681b313220b1c62b403b8c92191c0a1402b98a2316c11b8c59059a314462d817b0c92273462a80a30c2a00ac62d8c510c8e05ea015c6330e762c544f782b3146a241c125803b016205e4136828b005505ee62d823717da315462c817b17da20d462d8c5905aa1c9426189c885ab096462c417b93de2de41e284ef02f50b364228c54858f313462a8bcd1806073a112ceaf1d62089429642c1989a315c3fa895118a615ec3b0821f095e115a140c9510501073e62a86fb05fa073c20342bf888e3e8a15dd0a92156202c5c78974855f1af4196427b989a254413d407b80f61fbc13842ab863228c428942a9a15242ac4058542853b0b340294297866e220a0d4ce8b1c020dc40d48e17021609c2143c4f30a1e02b2140c89b0d3e219200acfb7002909ee416869884e7029416041a99c0206a212dc6f5121109564048a0280bf017c62541a9813a06a202cc62f00b104fe62a82471fea3ff40fa9009202212ec531813f2105016627d8058848f)))) (q (q (ReplayFast.packedGroup 6 0x33a0bdca0118b1027e0a08e9d1c02316c00380c10286003c4f78c4f01b6274c0138e8b00963c64194805307961e4c0988c3f01ae314c62c8ed71dc2145413c8fa31f560ff407b90b91dda172c7db8fbf073e04b40f081a1035a050c78c8e010652050402983cb189e030462d8007001e1e4c0988c3f01ae3b5c770851504f2036c7d18fab07fa03dc7768fb70b963efc74e89ef13a6009c745804b073e04b40f083b9011606cc0a18f191c020ca40a080530796313c0608c5b000e003c3c98131187e035c6298c591dae3b8428a82791f463eac1fe80f71f6e3efc09f82bd033e0ab41dc840f0be60e9c609812d03c23bb42e58e9d018231640038c5b0026420c1dc840f011642646298e010c2612ec500809f001a12341f583df083a3fd418d830f0a123ff406e82212152078c70b854106c21a2c0bd41b3a10605f20d6c1430182316c003800f18a6316450084cb02990686819802f1fea3ff40f18125145a0e740c983af03cd064e1c98c01055105f66298c5918b6001c0608143027e0af4156819f206600bc36b8ff51ffa079c0698c3a82f71b741cd81d281b742e462d8007018227bc0a08e9d17da31646298e010c262804258834f1d16012c06d8c5918b603040038a010996420c1d7840f0c2612c425d81431e323804194814100a60f2c627800f0f2604c461f80d718a63b5c770851504f23bb44f7862f0b96426400a817b1402132c84183af081e12ec00683eb07be04ec108848d206505ee3898275029a40cc09d86fb162a0b440c283e10e7e289439c85ff04e62c120a6c8eb0681050e2ac8c4e82832fb4060800718b6316415c8141057203040038c4f0ab204fa0a0cc4d179a2084627827b12a21fd40a08559189d050600789ef051a1f140dd81b717760efc5a984fb081e1cfc226413f801e1e4209dd0091fea3edc2da813f0b620c9c1c7402f854627bc610802e82272c7c5e4861a8183315c62d80c10c92191409a41098c5e274c6488b3912e61cbc38789c513ae1af43b4872a8183315c62d864713de192400383af1c020ca474582c9079631348198645217218f431c8cb7189e426462c8c5301ea2fb402d80e92012024441c8831106e3c640078613210605940848b0301463edc76b8ee10ff2015c61f859b02f6316462d80f50c92001c1d781091606191c32280e91e3238041948e8b05920f2c0078c4d00b620e476b80570ff230fc2cd8ee11f6e32dc0b290830c2620dc418900917da27bc81990b90c7a18e4627909918a6085443e80c10e5e1cd439c8e1709f606147d18ff502862c4425c857306ba04ec0a081c7187605f2060cc5b01ea32dc62c82130c92191c322805b10fa001c1d78b031f6e03a441c800f02ca420c41b883120122fb44f79033217218f431c9099134e3fd425c814d0226030400f83a7187605f45888fa282f73a74025815302f61cbc39a87391c2e13ec0268185002a08f47d18ff50b6a05f47d585ef0296071c7df8ffd17be16e441e417b98b2316c00380a302a62c0c7db84bb201240cc84c89a71fea12e4367814d0dae1b74153832f0246165485889f1145a091c2da85731d620d44433811282a7184c2a481c910b5053662c9033000e4264629801901a620340be410998b632dc62686490c8e1914074805b1072001c007816518b203d484184bb0c263c6441b8831012240245f689ef075e38041948e8b05920f2c81990b90c7a18e4627909918a204c406b8c3f02f6316c32486470c8a03a478c8e0106523a2c16483cb189e04c461f80d718a2316407a8613000e003c02d8837106231345f689ef075e40cc85c863d0c7232dc629887d02123b5c14d8ee10a2a09e40a186ab05a2053427d815282f73a7402581930e5e1cd439c8e1709f6281c27f8a910a2a3e8c13c8fab07fa146c36786d70342316462d8613189a001c629804702f61bec60182d1133e07744b2898a834306147fa8447048e28b44f886e1054e0cbc0918595216230ec2ee885a83273a2c700832905920f2c0988c3f01ae3bb462889a70326145476b8ee083273fd40039083097640247459033213209e425c86cf0dae05ec0c9801f18761b74153832f0246165485889f1145a091c2da419398b2316c30980070122402481990991c02044c467826d0d861aec43384950276385c52a8eb11f4616d43408fab07b217ba0c2c2d102a505ee819800721323164629801901a605f41fe8fab1f45059614d8c4682a7267c4c58427096d050e62c90830976402484c8ff509721b3c36b814318b2420c80490990032011c069817d047a3edc1db823b006a238a0a1c113003e30ec36e82a7065e048c2ca90b113e228b412385b48227184c23c822b087612544c68a2a81a71524069885a81eb19243228647122e217c444805a81db31546018bca81cf4264846909d2166110c28840e198aa00ec64883911449036e11d8a310e25004613480111445033e50484e480df1914504406b89860a5a01dcc551806299c5d6402b97da0b5c1b4400798b6001c3248c55189e00ac5f686450c8e27bc355803b14ce0b5c1b48c56807700ac6278c5b000e19243238c55162a27bc57f8c57180600ea026ced71c023a2c1648ee1189a07bc627403b975a3082003cc550056001c2378c56800f01346298c5b18aa001c5348a6714d627bc76b8e011d160b2477083290192) (q (ReplayFast.packedGroup 6 0x40413b8c90824b380419480071896239c70a829d07963b5c3fc8c5b0c8e313c2ac8f19187e1924084903301be0494516824702723e8a092ced71c020ca40038c4b11ce385414e83cb18b6191c62785591e32015c3fc8c3f04f200ac324810901be25cc62983951f4604e41f78247024a42a4855880b171e03fa0adc135189904e639784471fea2c545ad4125a13212ec09c9083073a049206fcc5518b619240038c4b0c8e1cbc58a8b5a803f048c1b5816e8037050c36b901101be12ac00d801f145a30ec092c9f10966056c0a9860a81bf40442558a2d13e21b840a2832f0246054c0b7880b183a200a015c12501be316462d802b09862804525823909ea315c00380d482e70ebc209412598b6191401540df98aa00ac0038c4b01be2cf43978c5b12e6098c3228c4f0df62c5404e8c590c26130c62980dd021627bc1698a3303f603fc192896b0472090411f88931382168c62640df98b2316c01584c30c860964309834b09ea315c11c800701ab312c4b9810b024900ae7db8e010652001c62588e71c2a0a741e58c5b213231644b981a70d8640243098c4f031e12ec1d78c5721063b5c3fc802b000e312c6278c5b0c8e063c629845d1c020ca44738e15053a0f2c62c81a70c26315c76b87f921060ebc25d85cb20121b0c4b98fb721322cf4397809d021627bc465855901ba027c476883f032e029478c831b189a3a2c46e8099187e1054208828706ba112c00c85a1009a08f40a08173047208dc06f8eed1fea08a42da86a7048e2fd41b08be10dba07d406a417386160f6c1b6402ba0662cf4397809d0216232c2ac826301ba027c476883f014a3c6418d8e8b11ba026461f8415050e0d7400c804d047a050436b86dd028a05cc4f78649139e07ec0154173841a048c0a989f1145a1f242da8ff507c205cc06f418f98ae313c62a86fb000e312c4b9862f18062cf43978811021600ec24988ed01fe21b43cf87f30f9505f60a28a2d041a27c40a9812280cf40442558a2d13e2019c0a2820d0246054c0b7824d04aa200a011c5ab056a008a0bdc45f07fe13320bbd0b3051105be859860682d742cc2c1415ba1620a220a9d0b10c0d05367d683fc828b42e41534143897210fa0a0c7db0d9d04ee20f86ce82731f6c3684133883e1b42096c33f0b8104a660285c081730a6422240a181720282092c1451895044e1608c4e80b3324402c410f8996063a082c1e918b503fe1038c4a81ef308c089406b8c8a01aa06fcbc1189d036e4b4873281a7130c133403d807a312a064c4c701350026614800881832f440e040b9853a116204ccc3f00ae166a045c6490c8e040a029c0df029900265f580088097130c30983af098a0eca00ac9ef166a02744b98a14800f001c62b400d875e280420784cb0e2600341ef820e800f03040038c5b18b22fb404c80c1000e316c62c80530472313c05c800718b6014c6278c530ab2003c4f7823f04822fb462c831f01162cd44e980150986100c0258275036a03fc0b7404b868a0efc02540b9989a09ec5e6882112a20bf4140825b04e2313c3fa8951179a0ebc04f841309ea0f3c299821e8133314430a86b7046e043c25884c9099604ac4f7834f189a1e4c41a8c76809700041738bdb062d00566298c5918b6001c029831f1f6e313c0458fa313de274c01380431f563efc70083291dae03242e582371dda295c2ac8f19187e05dc1c1859b002a3a2c85c800f047e090411c80c1213205348419033005e3fd42da81e10dae012c7fa800718b2420c25d8c5b075e184c629819f001e313c84c82b9034a2e9441385ad04b6034c42d824d11ba121404c8139017204a2069c6dd054e08340918595216227c451684011ffa304c2dd814b071a2eac3cf82dd0fe6197a025ce9d00960e7c7fe81e3024a28b40c985a68117314c62c8c5b000e014c18f819f189e156400789ef047e09045f680c10c260ebc04584c30af206c405b84c5069a1fac2c9859d049e0d1417082cb090a11a40da831b0ce6170c08283a28117316462d805318a6001c04f8e8b1c02034c62c8c5b00a6314c003809f2172184c0cf8c4f0ab2003c11f82410472030415c81a5174a010441385ad01b6096c04540db98a6001c0608c5b00a6313c2ac800f047e09040a69033210608dc77682392132010c70083291dae032462785cb14ae156478c8c3f02ee0e0c13c825b097640247db80150b6216d47fa8bc1175604cc7d140d39d3a012c1948ed70192313c2e582371dda295c2ac8f19187e05dc1c1804304f242e4060800f047e09040a69033210612ec1d786132012067c11c90991f6e005411e813b1782034c0d789d111f20f8446d40d38fd6034c353838f025a16c485480bb092e0af41ab81610a0a0fa452540d398020d443fd83cd035102ee85490ab02a6034c04c874e813f27bc6278bed069e009c39286ef04fa0f92045c15301320932029cbed0182001c62d8c5913de06cc0608c5b000e316402984c31401014e0608c5b000e314c62c809f146205ec0a18f191c020ca40a080530796313c0608c5b000e003c3c98131187e035c6298ed71dc2145413c80db1f463eac1fe80f7013e05ac0178ff50b6a078474e89ef13a6009c745804b1dda172c1dc808b210605f42b386a71802056c05d829482f71c4c0bd41b3989a20840d041ad93ee13ea0d0c613075e) (ReplayFast.packedGroup 6 0xf2c487872513923c6461f8c4f18ae25e45e68c4d1d1607b41f7835d07421ab41fb8bc313de07646148c23210640cc8048eef21320afc02b8c5b18b2001c625872f0046420c81990091c020ca44738e15053a0f2c008890f07421ab478c8c3f07ee050c36b8b1518ae1b0c7778c512132314c0de80750b2202944ac8ed705421c84064855d02e2009a02bce9d00ae04dc2df896716ad018e62a8ff5001e12ec0ca8e9d00af21ec07e86d70f9228b44f886e1028a0834091815302de0e4c40183971406013e29f856f202100d662d8c59002231440038c4b046e0964265831111561c9462b8c5317da00d40088c5b18a208dc62c8bed04b21c9462b804f18b631640088c51000e312c11b802304b2132c18888ab077a103c30a8c530102015c20480c701d5015e0038c4b18b631640088c51046e096426583111156020462786fb17da1b0c1de840f09ea1c9462b872f067631dc4f7805b167a06543a4807715e20d7c5388348809f31345e68978806b315420489ef03423134040872f18ee2cf40ca80768057316418c8489066218541de8869076e067c5238a610846274426586e508a6174a013c55100cd008e62b8c5b000e312c62780f50022314411b802318aa1bec0138b430d8600d462c804f08f62c54553802a809f314462582b70102038c0728713085207c420580bc80572ab42754023804e00d40088c51000e312c62d8c590056316c01a802718b200440038c4b18a6008c6298035066a117462d83b5004e001c6258b430d8631640088c510c2a20d441b88311072003c11b8647025e067c2838455027e12c42f9847b08fe0dd4049870b0b02294c167402380461cbc02b402398b603d462c801118a2316c01a83b5000e312c11b8c53004e2d0c36186150bc6103c27084cb0bee17cc011847b0e0a1c2c0528c5318b2316c0038c4b0022008c6288615046e12c41db833508ba0ed45f686c3115601d44f784550346108432c805b08fe0e041ba838704e2060c2a78af10126089c1b685210e86013c17b853b033621b2015c063106a20c4015800f0e5208dc32381bf0102231a031c0f518a20ed411b86150bc6132c2648c51189608dc5f68b430d8622ac4f78b7113ba26dc040847b0a8e02940314081856e25bc3c8407598a208dc031c2b1089d00ae418811b05ad009e013803518b6191c62d801118a2001c627802b18b1015e2fc802392de067c1db845d076a31440118647046e0cd430a82b70f22038c07288ab13a21c4c0bf892f122607ac12889a9039a072c12b8366806b315c0088c5118b6313c0038c4b046e28147fa8c5516721cbc8198c590c2a380419488e71c2a0a741e5890f1dde42643618bed01ea27bc258802b069e18b47458f19001e04fc0ca908303da30fc04282b71d3a09e476b85f901360aec10180570a7e3e8a014cbe10052078c03a402b989a1fd44108951179a18a444e80350ac6312c11b8b390e5e1854258897917d621cc438878d09e621545fc8914804f31344108c55000e312c58a8a5f13de018c01386f102ba1b6c10d87b9189a2f3401540599f4602e202bc5b500521b5c36e8145041a048c0a989f1145a078c7d1856e808312ec09940398d162b6201acbff01ed00ae626881905e209c2008c0350056004462c8c5b0986314c14b8c4d066e167c01c83b702e628040258c5709ea08e42a68c4f04ea0f942b486ef09f6044a01ccc5718aa004462d802b18b200d42618c53052e11bc6264029897615f2008c007007200446278c5718961c3c3a887bb0e5e25cc3068009010217e44e98b390c5e324402c81ff005213c43cf84a709021ffc3f98a490c6a12445fc89548023004462980350056313c2ac800f081100e662c8c57013e004401a8c592106315c015803918a60c6462d83af0976184c80483b7072a380419480071896239c70a829d079642646268e8b025a02a48198c4f1dae172c2ac837d1e3207cc576805704f225cc0558ff510f61b5c0208f1918b2316c76b8c53033e0c641d780071896239c70a8e010d4e08a47768237014e291c09f85f3056a0ac411280a08083053403482470926027451687b913e2237402040ab98ae313c3178973102202ac21383e1126209d451282d1133e12da055cb1510de02b434b842a8153316c00883af18b2184c629802b076e00d42048a6101ca132c1d940118022315a050ce9d07ad004600381a7002200e6003872f189500460038c4b18aa004458a803914d60b4a01ccc5900560c6462d8613000e312c4b98c55189e18bc37d8c0300762044135886d0d7a1a4c42980ad00721fcc4aa8767167a253a01ccc5504e2269401c40758dae1b740be401198b2316c309802b06320ef42448411014a22c44348007189625cc62a8c4f0c5e1bec60180110076204451d82d704d621b435e88590bfa2ba4573876704320f24219401198aa1bec3178007189602940158c5b077a314c19a8c590c2625cc01a895f04b219a4120823f01b202a405585890c02118c1a48b1500762044072826b10da0044573885880831b8403a401f829a01a43e48a2d073a2fd45f09011140631cc3708145003e083201acc5b0c8a315c62d864902b6001c6258c5b0c92313c06f8559001e3c642e58ed7005638044738e15053a3164629812515da0df43cd8e8b1dda2f3441080a10ca23a7401a81810082))) (q (q (ReplayFast.packedGroup 6 0x1914629800500ca0ebc1d6895f18a2316400780970b7a0c64500804b0c2601c42a680330656015421d8c4b0d8a21d4437897308f50196629800518b601a462a8c5b0c8a01940e281c307a6257c628846f18ad01a6626806b18b101960018821000a316c32280970306019462b846f18a90196628823701b226ec15b8420804321e403d400598b619146298069075e257c628806f00d2420c62b8003104217d47db8fa31e32316c32283af12be3a7476b8323026230fc5888c53000a166c62885cb1dda12ec804903318b24264500804b04fa044413a83431fea21ec36b802118ae25b417b81ad0ed90086744806500420b641238389145a094c4f8880f00221b8406380e7100607940bb82a9013501be626829f009215e40d88073133a315c0188c5900de09f406a4031836215e4024829f08e2191406287ad011e08fc1208403006101a662d8645000602e462681b100d208dc0308a41078a26ec3a58c4b056e2cf436180e513de2fb44218bb10e4d01a605c8c4d03620a7c62d8645000627bc5f68c5900d213bc33b87ad1376210c1d5874b056e2ec4087406993de314c6268579009223cc4b181b1133a0a7c0398c5518ae300c3228003047208fc12080b702ce05840b6816905ee0c0c0c4822f058a19ec0c3808300d22ea45cc84e6810731643228579036202dc2ce80bf0806184c628804918aa315c6018003104a01fc161822d015e020c17686fb171e0dda057c9ad05fe047408a80ae8173315462b8c0318b6191400180b9046e257c1e083c3122226ec15b82b318962cf436189ef10422fb455c80770df206343a584b5097d02e662b87f518aa300c62d86450006314462c861313de03044108bed01e62f3407b8c5b0c8a0a7c0d880b9020219dc4dd87ad0e9601a407582b7021d03de0888a0909de0c441e1891113760adc05380c50e9601a408780ea814f315c60187f5179a15b4317882113de0a3c28588df118203dc18083a5014e2ea42068afe8223315c60187f5179a15b40798bed104203044f782390202225c3ff89c111221bcc3fe410f95ae01da080cc57047217b44098271134a0824307823117122e0c26b84a080cb2fb47448e9d1802019403e40fd828e066207cc3450a9a00ca01bcc4b018a00dc62540f792b21e1a077cc5b0986122a037c23918b60ebc037403f80063a7401f40eb819603341d58325099d03966258b3d0c61013e3e48a2d13e21b840a2820d0246054c0b783931006280c600804e81c70a7c0d886770522090a01fcf19187e3b5c01f40df8c92316a06ccc4b00be03141598755023e10e409380ef0f2d03265028c4a81731ffc44b830509a60adc05c40c7a01212ec5d7401197c2004401a40c39896031402f82348173145c62540ab88be3a746268e890bea01f45be4069818a1d2c4968c4a80433a2416c8c4d0b6a01a457680210296030c3cd40a990c6192a027c6a7009d01d67db823d00e9029e4f78c291676040a005c3e7001502860bd83e6813742b4106816b0245025658a8a5f0855024e2b583ec8027402425d8075072a0502006ca31063e0edc102800d002604aa02fc2b300bd01d67db813b1f46203a02ccfb717ea0162028c2af1895013636e8a2d13e205140a98123008f0834617832e806b14fc2b7402b985e191c4d3402798b61c4c51940239f6e03e2008c021029626e2003c00718b2316c01184c30022122c6284007800e312c0118c5b18aa3164261801118a208dc322842914d6009c58a872f05a5009e62c8c5b0022314401184c3046e0442011cc4f004e20d462d802b0c8e192401180350022420c62b8821189a38040038c4b11ce385414e83291e3202141e5890f187e3a2c4188837213207b413c8c4b0e5e40cc25d90090d8627bc59e8b5b134e2c7c5878ff510f616d436b8247145a27c43708145065e048c1f981528057316c0118035002231440138835046e420c62b800f18a62084626819f097638040038c4b11ce385414e83291e3202141e5890f187e3a2c1ae8839106220dc8048eef213204fc02880a7037e020415a8c4f1dae01342f98e9d045209e41d38203029a050403a803518b600446288027106a08dc01180a70be62084626813f056a001c625800f010220e40288c53033e0ebc62c861508ba00ac06e810b0d8627bc59e872f06760c6c14380ad032e114402383a907b616041b74075a0661b5c031cc4b0e5e40cc36189ef167a289c0c588dd0dba0514106812302a627c4516824700d23fd402bc2d10cc500d66278c55000e312c0138831106e00d439782d1162a0b4a01acc550df600446288c5b004e20d411b8821189a20e468f883118b218540038c4b18a60ef43238a170bc60c4427a8c57099622ac2f280810db21cbc0a88b1500761e1410d82d709e209dc04a86c5021d009e62d8c57004e192402d4027800e312c01a872f2066313c62d801118a208dc01190091c020ca44738e15053a0f2c4878eef0742426462c8bed13de2cf45198725139225e462b90831f463c645e686ad187e313474583f703da0fbc0318c5b18b2001c62580350e5e0044628823700462cf45198c5717da1c944bc8bcd189a27244f786c30c2a198c192840f004e3fcc00783e1032a0204056831900ed009e62d8bed18b2001c62580350e5e0044628823700462cf45198fa31c020ca44738e15053a) (ReplayFast.packedGroup 6 0x4dc3e48a2d13e21b840a280470246054c12682611dae013a01cc9bb035623d201bc01d0006316c002800118ae00d400d8c55180631443fa8bcd0043037c62d823718b20c444108d370c3231545f68b3d0d8613940048325078601344e889bb056e230c01081910612106440c401d803631544f78b3d0e5e040a00dcc5b000231448048c5700063a747778ff318aa001478c8c532066312c70b82b301460ffc22f80a1121e021461f8279006a313474485f51042030403e8c590466006c2da81350286037c614875511be3b5c09b8c010f92007201acc510566031414f8793087a037c41c805a8063316c11b8789051e23a40ec82f8804f27bc59e84210f42022a011ceef18a23a746268e89015601f412e401b9896314430c823700be0f4c01b400198aa315c601862f0002006c62a86fb0e722d4454e8094803b28b41ce90831f46004200dcc5514be27d4464899f15461e8a000cc570036000406f8c55102218bc054803b18ad00060018c5718aa006c40889730c5e300c01c8f1918b62fb459e86c318b20004011801d1d3a38540508c55102225cc098803b08f6240c52e401d987e007402180170062032c3a580cd004d00c662d80430622000c74e8e8b1c2a01f422f8c4d1e3223640448ed70069007601c8c57000618bc00d8c551022324400e80010d862cf44b98c03007a032c3a580cd13b6062c249803118aa20dc02b403d800a316c01c8c57000618bc00d8c55102200740118c291846316418c80010c261b0c5f689731806313414f80551dda08dc18882930f122364474824908422d5c0d18117078619d4026841511ee240c16e8725007a1984391897915de2b745b784df0981015662a803918ae000c002862f0036420c40880231852308c000909912e6402474585cb1fe63c6402a8c570c5e006c62a8811192220dc02b405596ae04dc76b8e9d1c2a117c00582f504f221ec81986d700fa0afc7d1804e806b0a540494017802e0392018c0a518b2316c38983190c261b0c5f68973189a10840d1815503062514138851f10f226941c3867b125608fc0d586368047315401d80a8803b000c62b801d0035008603b8727002f2bbc61e40018006315462b801b18b22044648862f180600e46268c5b003a184c00186c3167a2fb462a881112e6314c518849504761c4c0128001002e0f04199831710c621b452e82d702b2265c17b87ff16ae029437d815f0f6a14c4567845a803b31544088c9112e600ec04e88928037001462b862f18aa27bc00d80df00b620dc168802280373b5c78c80031d3a385c0508c5b0072313414f8c4b0eaa04c461f8eed08be043484c8c590c26420c745807d2012315462b8c030b963fcc0028c5320661e6c57682790036308c614801d1462125411d80250e26005c1e0833302f2265c29482e305ee08842da81430dae008403386f915aa14c200dc5cb1e32000c70b845f18b600e4626829f18961d54776879b15da3a740508131187e043484c8c5921063a2c03e80c5000a315c3178c551806314c02d88370f120b4411f801b02f20bdc219402398aa1aac07040218b963a7403e8c010d4e117c3cd8aed1fe600d47d1401d987e09e48048ff318aa40cc7db85b502861b5c00e86a718023ac41a887e3072604dc010401d9fe630fc2da802300ce04f40188fa2803709e48048ff320663edc2da801b00461a9c600801d06a21f8c1c98bd300432144010404d87aa0c440d788ba804340cc36485b502861f24010404b819a236201ccc5708de315200dd0091fe6006c62a40319fe6315401a804f01fa019a012c0c514621eaa010c6d7009900467db880f213231640088401145a27c43708145041a048c0a9816f055200e2004c725069e315a002cc5b000a130c62c4005804a314c62d8021001231340d8829f00e615e4024899d0062312c002872f0f2900960128c508013008462d86450012314411b89fe804b008462d8645046e27fa004c00318a6008462c800917da316c1db86450166012c500832b01f21b1402e8c4a801300140018821004231640078c5b13de2fb40798c570012314c27684710c8a000c14f80490af206c433b80e3052208e411f824108060d942b082e70f6226b4138879f0d8a1bd432f8849111d0026001862f179a03cc5f689ef166a208462d8c5309da1914025827d098a280400482750656308c4a989bf0d8a2bf43138955016a053a010cc5b18a600940108c4d00d63162010cc55004a316c0108c51000a19144af83c10786244450280c28067315452f80b08043000c012800518aa297c6298c5b0c8a195c62c82970066315c5e68c030fea03cc5f6882118b608e440985bd08320082019c0a7038a070c1ea4025800a316c3228003004a314411b895f07820f0c48889bb056e0acc0198c4d0cee22ec3a588d0806700940018c5118b6191411b895f07820f0c48889bb0566312c36182b70c3231541fd8005166a20844f78bed08421c9c03b80b50f6606744314025800a315452f8c5b0c8a314c00186570066313414f80490af206c433b80e3104a01cc479899d047e090403f80b7004a02fc17b8c5702ce300c0b487a3045e08b420240338006001432b8c5514be316c3228c59022219dc504831101e2029a004cbed13de002459a8c53047208dc1a2832b0d8a119c3f48ab7156a0de423e400598b6)) (q (ReplayFast.packedGroup 6 0xc84629400380020024001883513de2fb40ba8c5b000a0a7c00585a90ab23142005c009185a27bc5f68005035606bc13f855b07aa3162004cc5300020344004878918b6090411f88eb0bb2312c06e800b18a2001414f88390522098c16b820103ee1b0c0858bed104203fc00181470ffe22340e888a5043a2a4439b400998b600041de8c53000203444f7800b18a22fb4002800d0cee23a4007872503b22eec62b8005000203444f78003001a036c0048c550df609945f68ae915f630a456f8af100ee12340fc827718aa2fb45e18c0301da13ac2748a2516de1b0450f8955111e07542f8400f8002096462c400998b6000c5f680010012006c029400998961b0c004400d8002316c0018bed047e090447585d900da312a005cc5b00062fb4002829f000203443c9823700c2312c3c4808113de00c459e8afb00ed002659e800902921c9a004cc4b0d8625cc5f6802d0a190016002800118a60c8462d400580062fb462688210002316462d800513de002c11c8237047e09040048c528017000462d83bd13de31643098bed189a20840674009877a034447581f90bb2126462589730d8601dc393854b0f662bec0698574800b316c62c8bed189a20840008c51046e18541de89ef019d00060008c2d000a03a462b400598b2000400280ef0ab23142002cc55000218cc0028001106a30b402d8c56800b00140008c55060e1cec00040059896001462d8a41189a316411b8645085e18542618c5507f60acc0008c2d01460f0c4f78bed18ae2f343fa80790ada2d544a08c2d0e9a00242e3810304ea02f42394009854a09aa002cc510ab200060008c5718b600246288619075e08dc00289ef17da002c0008c5918ae003c0028009001a316c628829f006a004406f805b107210f415b80188023021c62d8237020a0c44025400d98b6314430c83af046e312c4f78bed18ae00d4005cc4d1042139406f81348013000462d8c530006315c3178009189a002c00689d30212005406f8c59076e004c18f801080272ce4387872f00a21d444df877111ad0036006800f00010036001800b001a005c62d80010e5e314c0048c4d00920a7c2388c59076e004c0d789d1068a023417980fb014a1efc59e84a88027002c00980df12e6003400c401380023164841800d0006316c1d78613000a002c00b831918a60edc84c83951d3a00247458e1500fa117c397897305b2313414f8c570c5e172c78c90330a4612fc27e803f1dae010c77680d704ea0ce43e082790d8a214c0568425052a3004353814d00261b5c03140198e5e124c3b88b5a802f1cbc4b980dd13de2cf4131809d092621043b881fb02ad00360058009189a0a7c0008c5b18a6000c062801b001a125462c8613076e0c641378282801b03745f6831b00da20e421e811902422b443098c588017314c0008c57001231346258c5b0016003462c831f076e03d4008c0c500920a7c2388016801b316c002800118ae00246268c4b0016000c74e8e8b1c2e01f4050845f18a611c40628049053e023c2e58f1920663edc07a87931f463bb40988ed7005e30fc04c879b1fea2c4457684471f6e203c02090990976420c36b801118020d441c9851d0051002e0018e9d1c2e117c00580091d1601f40508c53000211c462580c5189a012414f808f18b6067c0028c570c5e172c78c9033201212ec00680df196e18f462c90990122184c02d8221210620e441b8129087a059461f82b301760bd47768b7d15da09e400c89ef01be0ebc01586ab0e7213ec0c240199fea21ec36b86dd028a011c091815313e228b412385b4801b000425d8c5b075e40240018e9d00123a2c70b807d0142117c6298471189603146268049053e023c2e580051e3240cc0fe810d0f2630fc7768c5921320244006861304423edc2cd90831dae300404986a700ea08f402c86d7048e28b44f886e1028a011c0918153215242ac61d88c50032011400f8ff507d60f8c52585090ce1006e120875c802f009401c808d05e6041c07d4009800a315c04f8c588003316c002800118ae005c00d8c51046e315478c80030012316c002800118ae005c7778f1900063a7401a8e1508be008c00180050002314462d8c57002e006c00e803518aa300c3fa8bcd0041008e745807d02c63b5c3cd4009989a008c4108e1518b217ac0c1872f13de2fb459e8027001228ca00ec00518ae316c000801718aa006c4f78b3d0e5e040a00dcf190006312c70b80350045005e00d8c4d002e315462b8c0310422f34019401b98aa005c62d829f0002314400d80df0eaa032200dcc55002e281414f8c57000231440028c5b18960314159843d1072016a00bcc5518ae300c0008ff3000a3c6481980031d3a402400d8017189a3a242fa80c10fea2f3416c822307ce243c0428c3f04f2007406f8c291a6e420c2b68fa3088e050c36b9099179a208462d8c510c3208dc8198bed0d86188c272881716aa0c9443182d31616175436e8145008e048c0a989f1145a1f2480e813707f2230c23584d2803b005c6268005026a315a00bc0031d3a316c002800118ae00d470a80371d1601f400e8c291846037c8418f1907fe117c04280a1121e30fc13c801b18a2402462a8c03046e3bbc7f9903317da2cf43618c5921320c4400b8d3718aa20dc4188056802f3e8c22381430dae00e415b88c3002e) (ReplayFast.packedGroup 0 0xc4f000e0004001864718b5000e0008c5b0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4084008009000000080002000000000000010008000000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4084008009000000080002000000000000010008000000810000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4084008009000000080002000000000000010008000000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 87, 100, 157, 175, 204, 207, 219, 230, 235, 242] 0x4084008009000000080002000000000000010008000000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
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
    exact (j8.mp hpred)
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
    exact (j7.mp hpred)
