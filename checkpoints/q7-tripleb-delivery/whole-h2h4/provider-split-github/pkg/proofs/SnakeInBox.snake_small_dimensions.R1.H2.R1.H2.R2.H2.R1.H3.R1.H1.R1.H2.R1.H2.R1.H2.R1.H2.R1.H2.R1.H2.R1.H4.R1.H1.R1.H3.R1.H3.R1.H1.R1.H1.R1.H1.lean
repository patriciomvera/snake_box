import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e635c698c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xba1540e815)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f63ac6586b)) (.fork (leaf 0x18628c41803) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xcad8e240)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xe618c29833) (leaf 0x13683c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1d62ec5588b) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1422644b889) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x128820)) (leaf 0x17a2d45683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1c23646b8d5)) (.fork (leaf 0xda1942682d) (leaf 0x133836))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xa213c2684b)) (.fork (leaf 0x16e2bc53827) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee3cc59873)) (.fork (leaf 0x11518f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xd9dac248)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ca31452865)) (.fork (leaf 0x1021e43a869) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xbbd702de)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x85)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x12c828)) (leaf 0x10f1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 19 0 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d61b435863) (leaf 0x105e04262))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xde19c17827)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1da3945686d)) (.fork (leaf 0x13a2444688b) (leaf 0x1408d0))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd259d338)) (leaf 0x3d05e0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d6394718c3)) (.fork (leaf 0x1ea1d439855) (leaf 0x1388c0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xb2d5e2ba)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1762744d88b) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xeb5cf252)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b23544c859)) (.fork (leaf 0x1de1bc3384f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2744a893) (leaf 0x144681286))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xdfdb824c)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1f61ec3583b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc357f2fc)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x640a813024043084)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xfadee25c)) (leaf 0x1d636c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 9 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b235462855)) (.fork (leaf 0xe21a433849) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1822844f899) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x13623445883) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xced96242)) (leaf 0x17a2e45a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13783e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023e4748d9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xce19431823) (leaf 0xe7dc8250)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f23646b899)) (.fork (leaf 0xe21bc3382f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xd219c32863)) (.fork (leaf 0x1d22a453889) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1a228448889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xdcdb224a)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23a4728c9)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xbfd782ee)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x6704e)) (.fork (leaf 0x1ba2844e81d) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x12d8aa)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ee3646b897)) (.fork (leaf 0xda1ac3282d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x10a13d) (leaf 0xee1cc1b833)) (.fork (leaf 0x16a2b452825) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x2023c4778b1)) (.fork (leaf 0x13e2444788b) (leaf 0x13be70280))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xd5da4346)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1da39471865)) (.fork (leaf 0xf21dc33837) (leaf 0x12163b272))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xb6d66234)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023fc778bf)) (.fork (leaf 0x17627c4d81b) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xea1b432863) (leaf 0xeedd63aa)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f636c6985b)) (.fork (leaf 0x1e61d439863) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x146685508))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xe2dbe24e)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f63b47586b)) (.fork (leaf 0x2022043c861) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc758723e)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1322240c809)) (.fork (leaf 0x17e2844f81f) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x12f82e)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 10 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(prev h 17 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e636c69893)) (.fork (leaf 0xf21a433865) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x14227c4e891) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x15226444809) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x121892)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x15a2944682d) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x112a23)) (.fork (leaf 0x1b22644a889) (leaf 0x1458da))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe65c5388)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21bc35867) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xba16c2a853)) (.fork (leaf 0x1111a7) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14224446889) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xdbdb024a)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1021e42c839) (leaf 0x126e46274))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xbdd742e6)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x5702e)) (.fork (leaf 0x1ba2844e88d) (leaf 0x149862))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xf4de2258)) (leaf 0x1101c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 19 5 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b235c69897)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x107607262))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1101ef)) (.fork (leaf 0x15a2744680d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd45a1246)) (leaf 0x2f05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e6394718a3)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb4d62234)) (leaf 0x1de2fc578a7))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1b627c4d893) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xed5d3254)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1021c434831) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x17e2dc4f897)) (.fork (leaf 0x15e2b45582b) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x145683504))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xe0dba24c)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1de3b47586b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x11f80e)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x12620c09803)) (.fork (leaf 0x17e2844f897) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xfbdf03de)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 10 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 17 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ea3746a855)) (.fork (leaf 0x1d21e434867) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x14227c1081f)) (.fork (leaf 0x14e29451883) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19623c45883) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd0d9a244)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x116a2b)) (.fork (leaf 0xfa1d439865) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb0d5a2b2)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd619431823) (leaf 0xe95cb252)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c23646a899)) (.fork (leaf 0xde1ac2782f) (leaf 0x1348b8))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023e440879)) (.fork (leaf 0x1722c454889) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16625449883) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12681c)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f23a4728a9)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13c848))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x11e80c)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x79072)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14a864))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf8dea25a)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xe21b43284d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xba15426845)) (.fork (leaf 0x15e2a4538a3) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x13e23c4580f) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xd7da8248)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb8d6a236)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x2023f470881)) (.fork (leaf 0x1422744d895) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xf0dda256)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1e61dc39833) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1d62ec578ab) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x148689288))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe3dc024e)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1f63bc758cb)) (.fork (leaf 0x14622c41803) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x120810)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x13a2340e80d)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xfedf63ea)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 2 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e635c69853)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x130830))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x15224444809) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xcbd9031e)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1e61cc29833) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1da2c45688d) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1422644a889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x10aa13) (leaf 0xe5dc4250)) (leaf 0x17a2d44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1b42682d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xda1ac2684b)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f63cc59873)) (.fork (leaf 0x14224447889) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x12589a)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1021e43a839) (leaf 0x125e44274))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xbcd722e2)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x87)) (.fork (leaf 0x1ba2844e895) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xf3de0258)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 19 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d61ec35863) (leaf 0x106605262))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x620bc1682b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fe3bc758af)) (.fork (leaf 0x15a2744688b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x123816)) (leaf 0x3d05e0b816a2c84a034)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d639471863)) (.fork (leaf 0xfa1d432855) (leaf 0x11e635270))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x11a804)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12a8a4)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1021c437851) (leaf 0x11161b268))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ba3544e895)) (.fork (leaf 0x15e2b45588b) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x16a2744c895) (leaf 0x144e82502))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xe05b924c)) (leaf 0x1f62ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1111e9)) (.fork (leaf 0x102a03) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc4581300)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xfb5ef3dc)) (leaf 0x1121cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(prev h 21 4 (by decide))⟩,(bitC h 36 1 2 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba35462895)) (.fork (leaf 0xf21a433849) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xf616c1d81b)) (.fork (leaf 0x1822844f891) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e23b4758ad)) (.fork (leaf 0x13623c45883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x122814)) (leaf 0x17a2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf21d439865) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ea3cc728e3)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13e2744d88b) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x129822)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b235c4c859)) (.fork (leaf 0xde1ac3382f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xee1cc33863)) (.fork (leaf 0x1722a452889) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f23d4798e5)) (.fork (leaf 0x12e25449883) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xdd5b324a)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e23a472869)) (.fork (leaf 0xf61cc3585b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xc0d7a2f2)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x6b056)) (.fork (leaf 0x1ba2744a81d) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf7de825a)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xda1ac2682d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1722dc1c837)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x2023c4748b1)) (.fork (leaf 0x15e27c4888f) (leaf 0x141852))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x124818)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xfe1dc39837) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb7d68236)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023fc7c881)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xea19431825) (leaf 0x12b8a6)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f636c6585b)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11462126a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da394568a5)) (.fork (leaf 0x1762bc558a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3545a875)) (.fork (leaf 0x16e27c4b893) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xe35bf24e)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1f63bc758e3)) (.fork (leaf 0x20220430841) (leaf 0x13e84c))) (.fork (.fork (leaf 0xb615429813) (leaf 0xc7d8830e)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x19222424809)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xde19c23827) (leaf 0xfe5f525e)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 2 2 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ba3646a855)) (.fork (leaf 0xd219c32829) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1c22844f89d) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1922a444809) (leaf 0x13666527e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xcdd94242)) (leaf 0x3643c85d0b616628849032)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11862926c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f63ac6d8cb)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1b22844c889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe75c7250)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1c23646b859)) (.fork (leaf 0xe21bc3582f) (leaf 0x10d613424))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xf61cc2d853)) (.fork (leaf 0x1622a453889) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1a224446889) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xdc5b124a)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x11d88a)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x5b036)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xea19422825) (leaf 0xf5de4258)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 8 4 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xe21b43584d) (leaf 0x1328b4))) (.fork (.fork (leaf 0x10213d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1161ef)) (.fork (leaf 0x10f18d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xd55a3246)) (leaf 0x1722dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf21dc39867) (leaf 0x139842))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb5d64234)) (leaf 0x1de2bc5388f))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14785e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xee5d5254)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1358ba))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16a2744a815) (leaf 0x145e84506))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12781e)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1da3ac718ab)) (.fork (leaf 0x2022043f879) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xc658523e)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x18620c21803)) (.fork (leaf 0x14227c4781f) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xfcdf225c)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 17 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d21a433829) (leaf 0x1318b2))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x15a29416825)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1962ac45883) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd1d9c244)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xea1cc32855) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xb1d5c2b6)) (leaf 0x1622bc5382f))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1762744d893) (leaf 0x14685c))) (.fork (.fork (leaf 0xe619431823) (leaf 0xea5cd252)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b235464859)) (.fork (leaf 0xfe1bc3382f) (leaf 0x110619268))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d22e454889) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x143856))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xdf5b724c)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d239464869)) (.fork (leaf 0xf61ac2d83b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xc2d7e23c)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x610a212422843084)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12e82c)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 9 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xfa1b43284d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xea1942a845)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f63dc798b3)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xd8daa248)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1da39462865)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb9d6c236)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x20238460881)) (.fork (leaf 0x1ba2744d88d) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xf1ddc256)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1e61ec39863) (leaf 0x11562326a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1d62bc5582b) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ae27c4b817) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xe45c124e)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1f63ac7186b)) (.fork (leaf 0x14624c41803) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc9d8c240)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14c868))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xff5f73ec)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 11 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 2 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e635c69893)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x13a2540e815)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d632c5586b)) (.fork (leaf 0x13224444809) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb215429845) (leaf 0xcb58f240)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1e61cc31853) (leaf 0x1368bc))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1622b45288d) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1b22644b889) (leaf 0x14968b514))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1288a0)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1da1b43284d) (leaf 0x1338b6))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xba16c2684b)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f63cc71873)) (.fork (leaf 0x12223c46889) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x12581a)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021e43a859) (leaf 0x125643484))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xbc5712e0)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x7)) (.fork (leaf 0x1ba2744d81d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x12c8a8)) (leaf 0x1111c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 19 1 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1d61b43582b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xee19c1b827)) (.fork (leaf 0x16a2b4528a3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e23bc758af)) (.fork (leaf 0x15a2444688b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xd2d9e33a)) (leaf 0x3d05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d6394718a3)) (.fork (leaf 0xf21d432855) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xb355f2bc)) (leaf 0x1de2c45788f))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f63cc758db)) (.fork (leaf 0x1b62744d88b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x12a824)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1de1bc3382f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x17a2d44e895)) (.fork (leaf 0x1762bc568ab) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1aa2d44a893) (leaf 0x144e82286))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xdfdb836e)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1101e9)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc3d802fe)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xfb5ef25c)) (leaf 0x394368670cc1963084504a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 9 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 21 4 (by decide))⟩,(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d21c434867) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1c22844f899) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e23b4758e5)) (.fork (leaf 0x19623445883) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xcf597242)) (leaf 0x1722d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1378be))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1da3ac728e3)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023e46c8b9)) (.fork (leaf 0x13e2744d893) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xe7dc838e)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f23646b859)) (.fork (leaf 0xde1ac3384f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xea1cc32863)) (.fork (leaf 0x1622a452889) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x340580a012223846010) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xdcdb2362)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e23a4728a9)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xc05792f0)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x6a054)) (.fork (leaf 0x13a2544681d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xf75e725a)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ee35c63897)) (.fork (leaf 0xfa1b43584d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xf61cc1d833)) (.fork (leaf 0x1ca2d452825) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x2023c4768b1)) (.fork (leaf 0x15e2444788b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xd65a5348)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ca38c628a5)) (.fork (leaf 0xfe1dc39867) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x11b806)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b627c4d81b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x12b826)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1e61d439853) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1d62b45588b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x144858))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe2dbe37a)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1da3ac6586b)) (.fork (leaf 0x20220438841) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc758730c)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x15222414809)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xde19c31827) (leaf 0x12f8ae)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 10 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xd219c32849) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xba16c0e81b)) (.fork (leaf 0x1822844f89d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x19226444809) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xb215422815) (leaf 0xcd593242)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3946a8c5)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1722844c889) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe6dc6250)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c23646b899)) (.fork (leaf 0xe21bc3584f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xea1cc2a853)) (.fork (leaf 0x15229c52889) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16224446889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xdbdb035e)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13b846))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x11d80a)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x5a034)) (.fork (leaf 0x1422744681d) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xf55e3258)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xe21b435865) (leaf 0x132834))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1622b41882d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1121ef)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xd4da2246)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e63ac718c3)) (.fork (leaf 0x102175) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb5563234)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x110a1f)) (.fork (leaf 0x17627c4d88b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xeddd4254)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be36c6585b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1be35c4f897)) (.fork (leaf 0x1762b4558a3) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe0dba372)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1da3ac718cb)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc214427849) (leaf 0x11f88e)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x14620c11803)) (.fork (leaf 0x17e2844f88f) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xfc5f13e0)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 10 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 17 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d21a433849) (leaf 0x131832))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xda19416825)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19626c45883) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd159b244)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x2023846e8d9)) (.fork (leaf 0xfa1d439855) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xb155b2b4)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x13e2744d81b) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe619431843) (leaf 0xe9dcc252)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfe1bc3384f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023f44087d)) (.fork (leaf 0x1d22c454889) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1a626c49883) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xdedb624c)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f23a472869)) (.fork (leaf 0x1f61ec3985b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11e88c)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x2102202402803004)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xf95eb25a)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xe21b42682d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xda19426845)) (.fork (leaf 0x16e2a4538a3) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1f63dc798d3)) (.fork (leaf 0x15e27c4780f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xd85a9248)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1da394628a5)) (.fork (leaf 0xfe1dc33837) (leaf 0x13a844))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb956b236)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023c470881)) (.fork (leaf 0x1ba2744d895) (leaf 0x148860))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xf15db256)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf61cc31833) (leaf 0x114e22442))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1622bc568ab)) (.fork (leaf 0x1d62bc5588b) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x148689510))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xe3dc037e)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1de3ac6586b)) (.fork (leaf 0x18622c41803) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x120890)) (leaf 0x16a2cc51833))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xda1341680d)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xff5f725e)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 2 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e636c698c3)) (.fork (leaf 0xe21a433865) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x13e25c0f817)) (.fork (leaf 0x14227c4e899) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x19224444809) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x121812)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c23746a89d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11762726c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1da2b45288d) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1101f7)) (.fork (leaf 0x1722644a889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xe65c5250)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b235c6a899)) (.fork (leaf 0x1da1b42682d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xbe16c2784b)) (.fork (leaf 0x1101a7) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16224447889) (leaf 0x142854))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xdb5af24a)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1021e434839) (leaf 0x126645274))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xbd5732e4)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x5602c)) (.fork (leaf 0x1422744a81d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xf45e1258)) (leaf 0x38c398670c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 19 4 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d61ac3182b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x15a2744888d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x123896)) (leaf 0x3d05e0b816a2c852034)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ea1d432855) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xb4561234)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x17627c4d893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xecdd2254)) (leaf 0x2023045c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1f63746d85b)) (.fork (leaf 0x1021c436869) (leaf 0x11161b434))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ea3545a895)) (.fork (leaf 0x1d62bc568ab) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x145683286))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe05b9370)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1021f43a83d) (leaf 0x13d84a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc4d82302)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x11620c05803)) (.fork (leaf 0x14227c4d897) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xfbdf025c)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 17 3 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ba35462855)) (.fork (leaf 0xf21a433829) (leaf 0x103e00260))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1422741081d)) (.fork (leaf 0x1c22844f891) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x15623c45883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x122894)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1be35c4f85f)) (.fork (leaf 0xf21d439855) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f63cc758e3)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x17627c4e89b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1298a2)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c23646a8c9)) (.fork (leaf 0xfe1bc3582f) (leaf 0x134838))) (.fork (.fork (leaf 0x10210418821) (leaf 0x2023c440871)) (.fork (leaf 0x1d22a452889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x13625449883) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdd5b3364)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f23a4728c9)) (.fork (leaf 0xf61cc3583b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc157b2f4)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x72064)) (.fork (leaf 0x1ba2744681d) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf85e925a)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1da1b43584d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x20230440841)) (.fork (leaf 0x10f1a5) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15e27c4788b) (leaf 0x1418d2))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x124898)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1d2394628a5)) (.fork (leaf 0xee1cc33837) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb8569236)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023f478881)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xf05d9256)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1e61dc39853) (leaf 0x114621440))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1d62bc558a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x147e88288))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xe35bf37c)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1de3ac718cb)) (.fork (leaf 0x12622c41803) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xc8589310)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xba1340e80d)) (.fork (leaf 0x17e27c4781f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xee19c23827) (leaf 0xfedf625e)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 2 3 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 19] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b235462895)) (.fork (leaf 0x1d21a433865) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x14227c4e821) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x11e23445883) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xce595242)) (leaf 0x1111b3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1b235c6a8d3)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1b22e44c889) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe75c738c)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b235c64859)) (.fork (leaf 0xe21bc3384f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x20238440861)) (.fork (leaf 0x1722a453889) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16228448889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xdc5b1360)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfa1ec3983b) (leaf 0x128649276))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xbf57723a)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x6604c)) (.fork (leaf 0x17a2844e81d) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x12d82a)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 8 5 (by decide))⟩,(bitC h 24 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b235c63897)) (.fork (leaf 0xda1ac3284d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x10613d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023c4778e9)) (.fork (leaf 0x11218d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xd5da4246)) (leaf 0x1ee2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e63ac71863)) (.fork (leaf 0xf21dc39837) (leaf 0x1398c2))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xb6565234)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1478de))) (.fork (.fork (leaf 0xd219431845) (leaf 0xee5d53a8)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1b634c6585b)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x14227c4e89b)) (.fork (leaf 0x1762b45588b) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16e27c4c897) (leaf 0x146685286))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe25bd24e)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f63b4758cb)) (.fork (leaf 0x2022043e879) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xc6d8623e)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x12222408809)) (.fork (leaf 0x1be2fc5089f) (leaf 0x160eba296))) (.fork (.fork (leaf 0xd219c23827) (leaf 0xfcdf23e2)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 17 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 61] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d61bc3686b) (leaf 0x105603262))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x7e0dc17827)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x140850))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd1d9c336)) (leaf 0x3d05e0b816a2904a034)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1ea1d439865) (leaf 0x138840))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xb255d2b8)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1b62744d893) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xeadce252)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1f23646a899)) (.fork (leaf 0xde19c2782f) (leaf 0x110619430))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16a2744a893) (leaf 0x1438d6))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xdf5b736c)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d239454869)) (.fork (leaf 0x1f61ec3585b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc357f23c)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x2402803004003004)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12e8ac)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 9 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 13 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfa1b43282d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xde19c27847)) (.fork (leaf 0x16e2bc538a3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f63dc79873)) (.fork (leaf 0x11018f) (leaf 0x13e675282))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xd95ab248)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1da39452865)) (.fork (leaf 0x106a0b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xba56d236)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x5)) (.fork (leaf 0x13a26c4681d) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xf25dd256)) (leaf 0x388350660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1c23746d89d)) (.fork (leaf 0x1e61ec39853) (leaf 0x115623444))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1d62ec558a3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x13225c4a889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe45c1380)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d638c6586b)) (.fork (leaf 0x18624c41803) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xca58d240)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xde13c1780f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xffdf825e)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 11 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 2 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 18 7 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x298430041c3939a070c4e587430e790a262c9855c850f242c54b8908850b1b0c36389e4850721444f242819cae04d472c427f949a0d4a13ec70b0e120472135c80304d509ee2e085cd0bfd09ce4ce89b284df17e453785fa84db06dc107426b90020472133c0b901a60482132c5db14de176205dc0bb0241097e4e3868d14f61a2a12ec97712f6279212dc9d5107a2a4441b41df98ae077c62c42398472274a12cc8070239095e4e88257147e0b5a12bc2db13a1095614a828f023503d641a80f51075094e4e6897d0e6509464ec86f9049f25844a4424d896e121a125c88d11222792124c4b91306273211ac8430469091e440887d13c909161b3834d047b0bf417f811a847303ec4108235908e048203dc9cd096e01ec0e6423192ea2584247422f8fd21fb408e41d7939a075c51181d281f7274c40e80fb104108b625087208457081c114c2f505e2046a112c63f096e2732103c2990315080e17d82f90235080617082e7023d07fe73c8e88830b061465c41f9830a32da0fbc185196907d60c28cb283e706146584145828a2f320f8c145179507be0a28bc883db05145e341eb828a2f120aac155177d07660aa8bbc839f05545dd41cb82aa2ee20e4c155176d056e0ad8ba0838f056c5cf41a982b62e720d3c15b173506960ad8b988347002c5c841a182d62cfa0cfc16b167906760b58b3a833705ac59c419982a22c720aec15d1619065e0ae8b0a82bf057c57f417382be2bf20a4caef02e60524570419582e62b720c9c9c50f8d06464e0852a831f1ef44eb418d92c215ac395418b86be0d320c4c6c10c521a4a0c3c6150c2e2792024c049008a17e43cd89c8830b32b40008cae830701c40354181915622b408e401d939e0adc00e82be82ff271c3498a5f0d2105f658a8b1702f715b44e541618afa27520adcb9502522e5a0aacbb3176a044e4e48641022627320a7cba3143a2e920a3cbcf17a204ee09d89c70cd227220a2cbc1025a2f0a0a0cb831702285c5ac40c381862db2005c00b16fa2db40a1800b02c605ac5be8141165e2cfc5a8800b02d605445be814116fe2d945b38b59169a2cf40bd8b2c82872d0c5098b4482832db45928a07164d002e0be814502d62d040b18b3302c22c8c0ae8b1302b6050c0a3814f02aa05040058e871d0a2a8a005c00b156105060a08abe82ab0554564414f829e2b5a0a3c14715cd050e0a18af682b7056c582414582d6058c0a8815d02be2d545ab8b45167e2cbc5988b27163e2c3457f817f0292051456f8ae115b62b3c0328acc82ff2bbc2f98aea82fb05ac0b1815116d22dac5ac817916a22cfc598817b963a2c545018b1682f32d645a18a0d168905ce0b98acb02462b320b9c145159d05ae59a812b166d058e0a88161164105460b1816b02a205240a28af115e62bac56f8ae115b62b3c0318acc82d7057c580416382ba2c3a0b0c16102be056c581416182ba2c420afcaf900062bea0aecb07024a2c220adc14302a22bd20a1c14702862b920a3c14f028e2b520a7c155029e2b1a0aac15502b63a147418aa082b7002c557415582822af20a8c14302922b8a0a1c14702862b4a0a3c14f028e2b120a7c14f02a23a0c7408a9e82a3002c556414f82822aea0a4c143028a2b420a1c14702862b0a0a3c14702923a0473f8a9c8293002c555414782822ae20a2c143158205140a38e7d1cf62a620a3c00b154d05160a08ab48287050c0a28e7f1cfa2a6a0a2c00b1551050e55b814193862aca005c9bf154900260048a5d001504fe0048a5b001504d60048a59001504c60048a57001504be0048a4f0015001e0048a370015001600289f5000d04b600289f3000d04ae00289f1000d000e00289ef000d000600089ed000504a600089eb0005049600089e90005048e00089e7000504864e289c113c1047e4e189bf13bd04764e089c513b9046e4df89c313b5046600589bd0011045e00589bb0011045600589b90011044600589b70011043e4c8800a8217263c00541099316002a082c89b0015040e3ed800681ff1f6400340fd8fae001a07dc7d5000d03e63e9800681ef1f4400340f58f9e001a078c7cd000d03be3e5800681d31ebc00140e78f5a000a072c7ab0005038e3d3800a81c31e9400540df8cba001a06ec65b000d036e32c800681b3195c00340d38caa001a068c653000d033e32780068197193400340c98c96001a05fc619000502f62c780068177163400340b98b16001a052c587000d02862c18006812b160400340938ab2000a048c5570005023e2aa8002811b1544003408b8a9e001a044c54d000d021e2a58006810b152400340838a8e001a040c545000d01fe2a1800680fb147400140758a36000a034c5150005019e289800280cb144400140638a1e000a030c0070a1a001202fc0070a16001202ec0070a12001202dc0070a0e001202cc0070a0a001202bc0070a06001202ac0030a020002029c00309fe0002028c00309f60002027c00309f20002026c00309ee0002025c4c10011011e14080048087097c000404184b6000201ec259000100ee08d8004805304640024025822e0012011c08b000900860438004803f020c002401d80b2001200dc05500090066002801d000d005e002801b000d00560028019000d004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x389216dc2db1c710ebe1d78e2d0732388a1d7c2db1c6d0e3e1c78e2b073238821c7c2db1c6907e60fc839b1b7107e61588dc683ef07dc1cd8db683ef0ac46e241f583ea0e6c6d941f5856237020f7c1ef03ea0e4c66b41f5875633920f7c39d19e507b60f681ef072633520f7c3ab19c507b61ce8cf0839f073c0f6839319a507b61d58ce0839f0e7467741cb8396073c1c98cd0839f0eac66f41cb873a33b20c2c18503960efc64e41cb875a32aa0d3c1f9034e0efc64d41a7875a32a20cdc1f703360efc64c419b875a329a0cbc1f5032e0efc64b4197875a32920cac19503de02745d581ce832b051c5eb417d82fa07b40e581a7175105f60a38bd482e7066c1c7817d032e05cc0ca83ae891718cc4e5438b9152189c37c84328707271c362838a84e7048c1c14009801209ca244c1250511070e0db81c2831306244e344879706183c5c044818bba29942f1447b93961ca4533872688f315a4095875710be164223bc9d9091e293424540f581ea275223ac6b9139111ce35f89c888e3123c4ec446f890e2762236c73b139911ae39b89cc88d31c944e544678e46272a232c7391399118e39a89cc88bf001c3d44317862e274a22ec0010f6904c6098893688b3231c4eb4135826a265222bc13f09d11156095859088a3208c4e9444d906e2752225c83f13a9112640f89d284c3000413044439042274a220c0030aa504be097889c81d704a40754389825e0e2221fc12d0cbd10f6092806a856f0adc4e744398246009a15ac2b5139d0a36002828c824f04b4093417782ee271a219c1290c3507460e889cc83a7074c4e641d583aa273215fc2bf139d0af615e89ce85730ae44e744319196275a217c691138d10ae34989c6884b1a344e34415919a275a208c13f13590b7616e89d085a70b4c4e8440f90762752206c83513a9102e4a589d88813253c4ec4407801226ca202c94713b10fee39089ca87ef230c4eb43f592a227621f6c94d13b10fa64a489d887cf12244ec43d5824a15720d4c00909d50676208841513c5057e4ec87110e2e25220a1c1290df606dc30d863f139900de01b89ce813b06a404e8b8b1702183c5c1409d87aa06745b68143033a2db41ea809d02be2d7c5a3819b071e05f40cb8173075e065456c89f915b5050e5ac8b5d0286057a04ecb43013a2d121f1c23f04350bee6b982fb1ae905d60ba89c687bf02bc055811a87bb1dc42b585de87b730143648c0687b3216442f89e4875f0ebc576419d833a2dd21cbc3971c990f5e1cb8e4a87ab06745bb417d82fa2c621c7c38f16510f4e14889d087a31adc4e443cf93961d1439243cd9c4e118471443cb88b6113c4f143c99a3e0ba469043c798ae1d2462c43c59ae621246ba43c38daa06bc09083c1800a047a1dfcc93048632421decc6518ce315c62c8c4b146a310a1ddc73313990aee15d89ce8773273c15f89f705750ede11e8492876b02c426c821a87670d44521834a807f2744148837f007d0ec6422884113c90e063f587ef049b09344ec435986b20ddc1aa42d98cda19cc08e424384861e844e641a3844208420cfc221042206660e081bf023505e61bf838102d715ec2fc4163865221244e9415b85b227420aac67f0d0204720a8c1230a3d053e33d8677023905164e5895f0187189c390400b829e0ec40a2815502ba2ec40ad819f0332002c0a8816302d62e445c08b93168605e40618b45170616e458b40c3963a2cc40618b451706179c59340c3967e2cb459e8b5316ca030c5bc419983322d340d1814116c1067e0d18141033e2d945bd800b17250ec60a38bda829f2fbc5f683b117ba053c5ef43b182ba2eb40ec81f1038f051c5ec415d838e0ec40ce8b7b02ba067c5b343b1971e06745ba8b6d171a2e0c50c8b80833b05745b18b6102f2057e0a48b4882bb05240cc8b4e829306741d883b302ba057c1d78148876705f458d43b1871e2caa1d7c9c915d614ec57443ad993e001c65043ab99b2001466d439d93a2339c1538ce8873736b41548dae8733273c1cc89d71c3a248470f4399938e38742238e1e872f275c724832b1c8d0e56734813f1cd5068673880091ce5067e0cc8b5303420e3c0b18b2e8333067c1ca817d03310e561c78b2c872727446668279199507360e689cc8723272c4af862f0e410e3e5928161164d0e364ec895f0dda253a1c5c5270d290e1e4eb80f701de230a1c2c72713950e0e2ca85250a3d0dd604a83738b26165408e436b9bfa104c6ff434793ae232454588ca8687206c4e943418e3e272a0d8c1b113c5032e4e4830501961ae219fc9cf088e007219ec90714fe243a19dc48d13b10ce63ca85f8807f2744100811f007e095a19bc8a111460472196c68f138d03264e480c901a21ada195c973139502562fe8095064f1824090432181620dfc1a7431f885a10cc4f1431d821a073218dc09f0146046a18cc9d310422a2c41140958bfa02542fc431584020ae2186c81d13a50c2e46289d6861321744308120860b1ad44e441e998ae07a462c42599012096217dc855109e048216bc2d713a10bbe6058c2085db20fc535883885d720944e942df907e29b441e42db9c6204c471942d5945e0842163c34f14920d2a159cd431ab10ac66dd812f1b790aae72982aa855f292c24742ad8e7a2732140c2811cb90aae1408e5a8553225c4ea428b8bfe)) (q (ReplayFast.packedGroup 6 0x33d424f461b850212ac15585fa8c33118c54183ba8c2f1bbc4e54049809210e230ac9d712ba184e3dc830a80170f345f88195001518466e4833f1b950f365d189d709162e920ffc3cd13a105ce30881730a5207fa308c9c7139e07fc01c81728aa7154c4e745fd9b3e0dc46ce45fb9cce06822bac5a90aea0f522fcc099026e01122fbc1390beb114c21445f387b62f7a2f8c45307f1153e053854e8bdf04dc01545ed91be237409045eb823a053c2d6c5ad0a6e05420a1c11d0c4e053c4e5811d066e050a048c36306ad01960488065023903fe2d485ad023903c607f80f108990116022802a8bd3268c44f8952805700ac21c40838106022c2fd45e780ca018c2fc45e58bfe02042fc45dd93b225f42bf45d194c617722e7c60b0c1a27920c7c9d3031e17262b5830c8a1b29941754385870a298c286455d8aea1222286c9cb0e8614321c2c9cb0e8618b41c24277823a053c31c855c81a70fec069846884c309dc13043718b920dc44e745c99116274a046c02f0871022604680890bb1171e2bd826e8b83033c1e845bb8c2618444f245b9896e124a036c07700d9168e36081208b27315c3a58c5882fb0f6c5f983aa829335446b38d7c828305240a0817c8afb08842be89ca8b2334a42c7ccff1a2506363be818c8b1b37f446f8dfe8abb06042ae42ed85da27522c5c4bd096e15fa2c4c3fd147e10022c3cde11be1161660286d5180d0c266168c34817b35cc1848d74814b02f405284428b07119406783ba854b0a9414f811a836706cc0da811a8b0335246a8444b980a1b3c60340a188960284206457f87da2a5c20545598e8215622bec62f138d15b6219811c81b303641c2455d823a187c219455b824606622acc74713c9155e6aa85559ad63602036c06d0879154e65d827119791546042807f0bf509b611f826c8a9f0d8c1a6454d884a021c215454b9bca15266fa8e0682c7058c08f454789f20e6c14084ab038e0aac0f841c3836e27342368a6d038515163a281208a87044c1fc4541854a0a7c0cc453f86a2291c1a6453d986a312a07ac56307a902ee4ea857b081e03d405d85fe8a7300040cc45338abe0f52296c30b01b21052295c20f144e0852236c9cd0c7a1d0c23645218c0629ac2fe451f8c0e15c42ff41c3836e070c4e6451d8aee0f5228dc56b0efa176a28cc6670cfa068c4e34517843e08cc10a41c38c7a070a1d4c775075114561fd80a50709144e4eb8435138e18bc490843084e3063c13889d28a231dbc1d4c6630ed90cfe45783a913b1007600e833f1242271a287c5670c0e177a07ec43101fa0c2a286c62d08cd142e3b786710ed914264af83e88a0f1db40db8793139906f60de81bb023514161d383a502350cae19589d68a0727644ae889f07d114062d383d489ff229c454811c89fb37746f741f59b9e368c0fa44a79af23632252cd4d1ad1128e6a68d628943349469d449f99f6343a1d6ccfb1a290e761d6839c893b3174638449998ba31da24acc31188d12466188c4c83930724610409f813e2ff2247cbe317f90efe04f8bf687572f8c5fb439383e6129c6c741f3839612946bd41cb8396128c6b241cb839612846a741cb832e127c69e4197832e0efc6934197832e0eac68841978726065c0e581f319850e4e1c98cfc832f123c0cb849d1911123e246849918e5123612a849518bd09560f58491189107ae0f5848f186507ae0e4848d184507260c181eb1819060e04f81c917f1051e09280130406060a04fc1a5028e2f92013c00f001a048c0228255004d01ae092809f00e206d403543c38d9e06ac1e142899006157c09286fd0aee0a2227dc9890f8512d64c4870e873326ac4c343979356238a1cac9ab0f9105260a484b482fb05245b8817d07322e220d2c149034a0e545b942db85b60e5a254c4a9072d12c616d84b089f312a425844f79bf6383227acdf91c1913ce6fd8e0a89e337e470544ef9bae37aa276cdd71bd113ae6cc81f889d335bc6c344e79ae23612272cd6f1b09137e6a18d5a899b35146ac44cb9a3634c2264cd1d1a61131e68e8d32898b07bc683418598fa0612261cc7f0309130662a8c68897f314c63444b998aa31aa005c00b183112d65b881a4829312d40a48b4a896b2d1c5af41a19cc206820f8ce5f034107667308e64838f397c732409d813a30020cac09d17fd002e04e800b180505760ca8be6813b12d40e381f103b202740ae8bae896b06545f544b3832a2fa20d0ce6303410a0672a8280872f39141cb44b19c860e5a1ebce4107ad12ae71f83d685b7386c16d44a99c320b6a1d7ce17075d0e6e70a83ae871f38441c741f99b5607e20fbcda903ed0ac66d382b1073636d2158c2b11b85129e6bb84a59ac2128e6a584a19a72127e69183bf9a1a0eae1c98cf883df33240f741ed998e07b20e7ccc5039d0e7666081ca872707cc1ce83ab197e0e4c66743ab875633721cec39d19d506166478184834f32340d3419b9916066a1d6cc87032d07ce24e81f3075a32141df8c94875b0eb4651449d98de126662d8495988a1246617848f983e123660481eb97ea07260a38be0834b2e1c0be41478732051c0f581c9174e2e140d24147828e2f4a1cccb6f072b2d1c5ad417395b605ca0ffcad902e506860ff81a1072a39ba0d0c1a11ced07fe0ff8399072a39b21ccc1a11ce90b6e16d8e2f0732) (q (ReplayFast.packedGroup 6 0x24644e3450f8eb6297c28747a999061c9c640409d813a2fc45fd456d9396257c1fd44ff89fe15b23d3c89f13ad169e2d385ab023915862b083d48f4b27542068a8f08991e8643a82a706990ff6009800f0a0a12dc08683fc8e5f272c4b0877d0df21cba3cfcbdf091e30445f883aa8f33029c11082d585aa084a3cbc44306d2273a3afc2910ebd1e360698120860b27240a783048f171e4c2cb85fe8f1326940aa87930b2e1db2141c84b05051e164e386c10c5610aa3c0c78d0c16180a3bcc80513a91da63dd850c8ecb09c415f476386ca278a3afc35f06a9192e325868a8eb7159c30385e08eaf0e841d1871c8983084450782168973130425c8c5718b2313c6218a3518811d564eb895f06151d463ef89068c6706dc319466192e2272a277c5a70b560602276cb6d0c860502275c4eb09dd07e60fc84ee839f07e4276419b8336073a0cac1951825027604e8c1489df1984277474b8cc2379a1c9c2b11af2364a0f7c1f50aa605cc1e6839283db07b42a981ef1a111cf60f68d048cd307b468142b1856219a20fbcd9703ed1c76059871c8e5b27544c184bd1399118623089d08e4f1e144e546bb866e1c9a345c0530d75190632089d68cb7165c32d41c38356070a0d7c7e70ac606ba335c7eb0d15002649280088ca7138c33546318c622762113c221044e15f4215409780b2194a022c0970089199611082270afa10921c2c3851395146633c85188a031bcc2b18500828f00340a342a185421cb217cc3a505f109ce29b82728bdf1ffc0d7436b9bfa37fc1b586648147028c2f7473b84e227043df448f8966123a350c6eb0d41186630c89cc8e7308fc4e647378dfa1be439ac7df0fba04720a1c14313951cce4eb895d01f9046e1d083a302351cc637a83e883af25f40eb472f8c460fea16fc2df13a90e464e5856b0efa0e42396c3a104c11ca66ca81f684a3276445682508e4f04740a7863f0dd21c5a391c72313b11c9644f895d07e91c8e3f589610e3f1bb42ee47058fd61c1238ec0b502351c6e29482b68e33271c292866c8e2f189c21947158a620afa388c9d909b20cea244c561091115fe2bf89d88e1f221c097470792de1042382c1810d151bee0db85b88d172584376868a8d6b272c35a83fa8b8b17144eb46a18ac61a8237bc37f06ad1bbe059843c86eb0474121823f139214dc0a780cb06e902a605480ad02351b9619b833c8dc313ac27646df83922fc2197c32f13aa0f144e9453b8a76272236ecd7d0db719a46c882b08db323546ff46c98bbe297c2f045a38d8a168a31cc81710320c2a06ec0dd02410cbe6b9832f1ae917ee6ec8de11bee13dc27c82810bf60aac255863907351afe4b584108d7b15ec4ea46bb866e1ee422e44a7894e07d235cc88310f51ade1af89d288d7119453c846a8b3f167c2af86eb0d4117360998137023517163178919061508b64e5832b0b9a171411686b595060d02153c2a713a11ace4e68c41078e1ac66258c608d5f0e6c2a5c6610a9517262e489d280131e8c004440183c2047a023c3f9008e1002355c923124a0ec2353c9cd0af21c1c12946a58ff61ffc08e46a18ffe15e41ea42f985f20a3e131828f04c11a760a6800d053a00b434d43bd98ce0ef46208c4a8d37046c18d84388ccb10644f142738cca09ca34acc570ca23162349c9cf057628e415c46918cc23792347c5ed0b6f04342c445b58ace0482245c5b70b6a04721fbc9d709160fda346c7030d1725f44a9427184e2273a079c0f308b10eee3c983ba8d131dc44e546878ee215ac2ed46858bda000c08f4315939e0a4c18a468392c20fea30bc9cd03aa28140e8451d939603cc1fd895f13ad0c9e24589d683730d8c17b853e835f16a428e41ab8c2e06e44e64177980a301c0d581af023d05d63038326807705d401d81768cdf273c13482be8cdb271c3178919084914463ca851084f309e44e8466b89b2140a308c9cf056a291415e454793a625840c7450d93a6143422441ff83fe37dc27b86390a8d17f60ff8546895307fc25444eb8bfa13aa0fac6110bfa07d21c7c1ff071d0ac62fe82b089670f34259439d8aa60e720e7c553039d07b62a981ec898b154c2624195879a06520aec3cd02b9027e0b983cd013d02761e6809c84ab0f340b98254839705cc2a983cd0395065e0b983cd0aa6065c69d43bf82e60f341df448d82e60f342468c7083930f340b981c883070f340b98182834b0f340b981a482830f340b9814083d70f340b981eb189913e60ff84f885b707fc16d44b183fe12c21d7c1ff075d0e6e0ff839a89df184427744ed8c2213b20fbc5fd03ed07e62fe8d9b03f119a63088dd28cc318446ea465f8b3a168408e465d821a03aa32dc7710c99086610b8a15043119660a5814d0235195e1de8c2b18691956489891713c9194e02d8535012919264e383830a4e1b1432446518eb21d54090464f8a620e244f1464d8f2a19e43b6464b8fee1fe408e464994ea0cb22e4c8830b910a6e4e782e700620af214bc2970536046a323c133034519165c1860f1701190e5a1859b1689081e26e82068c8313fc30a811c8c7338246f68df08c6f1eec09046359bfa17b46ff4633847e026410a4631913e268c1fa453185c60b944f14523840209d416e41518a62148c0a846259a1627446968d2f0c3f0f246898cf519fd18766948d2b0792) (ReplayFast.packedGroup 6 0x37f43de8dfe91e3273c01a888c91df303c40742b5856a0ada476c909152624123d3c75b0f4e2432475c75b0dca275a337c2e10cdd233e05a88ce91d30f0c60348e58d76238e2b1857491bf34a442542c393b2258437e83e8856b0b0c15a419b98c2066a46ac3ab05dd233e4e78295079923366a88d668aeb1bac2ba419b9a2631d40cd8cfe91970bbc61b48c98ec60afa462c2ef09290f5e1c782ab87ae0aaa461cd011a25230624a849c917f35f46898d67117b34a44258d508c3b187442548b9980a301c0bb812b0d9d20be62086b3189620ba45acdf11aa237846b386dc916325744a948af98ea066a146c11f04020a32456c2ef186e312a019c9cf00660b9c15d48a98eb61f5a127c9d90f56093a15fc2bf139d229e4e782910ec614c415e4715939e0a4438a48a585ce0af22c8c59110950afe15f89fb057915262a485fc913b37f42f68dfe9137114c4e845018aee140244cc3c919e9128624f84a080cb109403286b4912f1ba4375811c911b273c1b382b68e6327644b0873091170d3c16387968e93315c3a48c588e7306ac3768739041d176604585d88f5b26943d6417382e6072c6af83c5094d12062938609090121f62e7848090bb271c33389190f091c06380885c90e7272c4b888718c5e1ad2136c0b104d90cb64e386c50a4e0cb2081c9d712e21eec081878c907320e435d483797e220dc4e44863810a177a1bcc37906b60d3a430c853058e1f3a0a2c9cb0ad60512061c9710185164668589d1139e33dc1e4859090bf0dc4441834c8e2f19dc31f871690bb15e42b04837877e20da42cc2350ace0c62429c37111060d3a10dc2330435186e1d7861a90a30c9c07544158e92047a081c103082920de17785f303e9187668589d11a02344c30e48238ed216d240dc7b906191b3e36786d50241205e3dc850c897b12f425b83f48abb15744e747b38a6e04723d4c175012e14d4301ca6b0c051b7e39a889310f5190e62b8c6088eb190c2f0807f010e11d2321c081011611d22e0c8ff12020fa2064c0c90682036c2e0455d890200e441b85de8aa70b241a744cd902e0d5210bc21d0466085a255c6eb0ab910e63dc85c8879b273c0178439059a0aea17bc4ab05550ac617b8823099907fe411874b03fe1eca0fac81b0c861b7a0f9c2f71036190c15841ef85ee190c40d81ee82e70bdc321881b0f5207d42a98173079a07cc6c645fb904617ea426c82303fd17f641185fc89430bdc25044df85ee137a159c2f70565027e321809e84ab190c40d825483970bdc40d86430f52072a1dfc643077d1236321881b09190726321881b0391060e32181828283190c0a042ef90360bba0f5c81b0c8607aa005c81b001630a461f428190460a02155c8230555212e17b8d3e907f206c613480f90363092228c2f71a8103e64e7880f057d02260448235024203e4228483d81a608e2133c9cb0ad625c43b48266907703ec13348398a6e0c12407c371101d0d2e1bf80b106951c563b187148a8b1d0c2a24027805e009a41bc371056d20d64d485a50ed9065e40d82f70c86342c0cb461b904612c430d45ed8f7a04ac2f643f7864e116454983f6905f318c6168494893312640cd48298eb6241a412c9d912be1cc2285ca41056904063c986e70a1503b608080ed01d5208e727872d1ca10bde69a82f71a6a27543f78d3685ef274c17b8d36904331441de40d981be03623a4c74903ce273240fc67d1391099e1fd826708d120764e987e71106110a40dcc1b0356307232bc9cd1886313c32b4819814e0d9c1a64343939e274c1aa836906851f466f88d7d0fa120161b38804902f0b2415f481580660b9c349431580660c52409c4e309b20fd2357cd810d5d20463488df48a5300e415b4247848e0baa24ec49d073900e62948039138d203e01c85da901b315c0f18c588d63079c6158c59186a1ac2405c23f016214aa404c7eb13a9201e1bf809b069d20161bf809b06a5117608e86a508b91ffe180834a8d6f1de43fe87eb0d6e0d4a3fdc64316da19140c141a58c8606923fbcc3718961ed23f9c7e713a91f863348d16868715ac1a146af8e521aba3edc6f10de604720d2c64503491f6611a882b106217923ebc90d151a242a33fc355142a0d4a219c67f08650d761bb835d069d1d8e1ad87628fab066c6308c748fa7121423f82108fa31b6c6f047cd8f9a10123c6c8830fa10f3e1e7878c8fa315ac41347cf93a615ac3e742b18f520ac41e6855302e607cc6c9419b8f52066a0f7c7a903dd0e763d4839c834f1ea40d344c38f52130a0c2c7a90309065e3d481968f9f274c4b0830c8f9b2a141fa47cb8356066412789ca8eb71d6c4e747c990f202dc1a6472f939615ac39744578936115a3e3c0fd01be04822a5c9d912c21fac20544cd99fe34643e184c71a8213346aa84e51ad61b846c084f10e52152c2fe47c39a321892127c9d90fe6093a3dfc5970ee21db238bc8a30e2d0c2663283bd078e0c223dec41b083a047a328c65113951b8e60286e3180d1ed66318c2b09291ece6ec8de08d0b107434240dd8a9a03742154437886e273a2dac5b513a51ec62d1862f02fd1ebe4d387ad8dea1442342c41b0d0900964e6823f03a600940e640298052100a2dac5b504711da64e988430ed1056e4e882dd13fa056a3d5c6f90dfa047220fc461083e24323adc44713ae)))) (q (q (ReplayFast.packedGroup 6 0x207c33d814f098223ac3dc82230e2a1724256848a840736241a7898706f20d946a3836b1bb2080a245c49708ed01ee1d2833f0cf2009c3e5807b06d2272a223cd13107e237c6b588fc887f272c61583c7118110f66f18df11c120e6c16d81d903420aac1c78e0507e3376427e40bd894605cc05e84a686f733d41bd43cd9ada36020d6cc05035a301a1bdc3ad1096342c24f436991da1ba405687dd09161a82002cc43139a240c00287b48637017402b85b4851b1674380426791d23012132cdfd0d0a37fa0e8c97d0bd106be60286cf180d06463488df509ee37846f88e0907360b6c0ec81a105560e3c7018e050c6a13f42c2864502e503163a585fa80ab37b45ef815d17e22fec227845b13aa0f1470789cf079233dc636809d0016271c1f083a7074a37f44eb8dd903220fcc4e489d5139e271c06289cb08fa0e9c1d2871d0a56090c4d189d7067e19ac4a5807b128206bc44985990dbe147c04b804f00aa09dc3ec81210f7624ea0c8cd890522136438e89730a56351c121812516da05041d5880f187612e41408d5d0322136440c82ff0635064648e8c3718a20ef447c866909920acc27286e109e2342c68b8d2d107e35ac6c087290d2237d4703839b05b6071c0f882ab071e380c6f88de10db635f46b38d5111be344c67f88af105e1fdc4648c4318c223fc065c97108c215ac064830d0f72272437484ab029e1aec1b9853708ea032c411412589b2009c1bf8103847a0eca064c9cf06d2213442940c59396271c23089c9067e273c14884d9074e0e9438e837b13aa224c4eb8971138e13641d383a50e3a14ac12189cf05220f841f883f3067e27242278a3f08b61184441856b0b3203144e6807b0466025c0e889c9112616644e384d9074e0e9438e852b0486273c1f9846108b6113c1f880c500f6025c4e682330ad6220c14889d7067e19f433b867b04221c9c11182650bbe00e40c888a70a5e12d4092856b13ae25c423089cf011a0f3429d875b0192040c04a41258a0a08f4092833b0e1a125c13341d18fae111c4678033126e141419d83050632208c424812d051a01dc0e880230ddd0dee478851911510c1624d84970e2903162cc856b1106275c4b884d9074e0e9438e852b04860a444e48313004e0dfc282823d06ae03141af8475060a18f441143138dd21c5c36f899f133215ec2cc889304de025c2ff85370c1623944b48843076208d42a286cd0c7a234c187c62d087d080e6ae82b0818b25c42958237024a009c33e814f04221ee411185c91276080c424833b092e0c3c18989e3087a0dec062864e80f7273411f802700f614122a9c553057d21864e7829112562184426c2c9057d1a7671e884d12fe3782325c2fd04c1137e0df8199047a098213fc88304fd130e02880550c95003e008800f0d3907b626181ec830b06140f644c589861312140c1850989076614081d8838f0a040e3445188a2137a471c4511aad20fe2288d54832b065441f409d813a20fa0d3cc7b034d203e608880e811302244e94815926627622f5c7350bd509de3d582768a0f06ac28347398dea1ce23fac815139d1f2627187c88f5f16bc3d7468b80a21a2a3f1c2a70fc51c360d5870c85771e0c15d47178fea238a374c6e90e2d12ae2af84aa87ef0fdc4eb441f8eb6107a0c9c2790325233e09b88ce926f273c17f82fd068a0ccc2e682d5056a1c9c4ab4027826e009a1cec93707391abe6b586ae87c706dc1f1457985e60d8c29f43bb939a15ec1dd40c38186272a07ac57901e925fe4bf86da900b222435f448d891a0e723b6c29106ce201452688068577222438341cd8f221b9c3b64021839a00840ea427f86d209fc42940f981f20aea4c4cc610931261e1798928924f249c3fb49838db625fe6be89759aba359a266c9cf052213323d4c05b0f5125ce179818a92df221c4f2496b8ee215ac26c89cf06fe0a4442982c707ba11d413389d692d315ac4b887b9104e1124179885e92cb25c43b44963836e08fc1da44cd85e60d7c266495b9aa635746b349599aba35aa4abc03904c925461b182290a7d253e2b88454891315dc244494d910e0c62301c1750c0602524a5c9611346254c37e86f90dbd1526278854885df0bbc248494985220c824a3c36906de0c6249ec2ff05fa067e2e6819e927725c43c64939847e06dc29549379856123249ac2f30ebd24ce3d5854a925f136449746df9106166436f4931920a1292497c1b7101524b62bb828a8aaf11442ab87288f3f1e7c407484b9a56212a1f1c5cd07c5249e4938c6092570da41af87ce92530d7c1a9483983f207fa05ec44b0b0a02f2398c29701191ac6083811e86370e941d385cd0635001617780050d6205da1e8c8b902e502b63ef87dd0d75009e0568026860b27243cd88e312e217243dc8838811727644d2873080d3047403483048103022c04083d0924f0f1c62149218b9a084220ac74f08a9078e62b8c5903c6105248ecb5917be2db432281f49193273c14881df03d224544644903988631843da89030d29079e62b8c590d2a079c0f183c0922b315c62c81e703c60802484c74b1be9241667b89cf13a2342c1e484a092071614177486390c6176a2aec56b0c161dec2ae431b8636068a276cd1311bd011627681a5008a2d6247fcc2d092123f66c08d510e52359c0fc86dd03fd23e663c81a691ef) (ReplayFast.packedGroup 6 0x11440c880b30e3a17344e58c2b078e124463088af19fe344c46f88e309ce02f4482849d092a09546208c05049a1974198815702b20ad20c8c9c90f36273c4b980cb139503e64e68c43049a1fdc17988af1a8e357467f8d0b01f104964e78291126a0d7c426410382260e2a040ccf717be057404e800b16b206942478bf10756203c61d84b900d2247461b8c51077a13143228b6d1392273c14883c9089e116c03d89d5078a383c26c89c7134621e44d4886d10ea38f4636805511f219a426481031392273c148857b0f3609bc2f285371396239418987b90d160d1449d882d049a0202081c9cd1886232412687f705e60ccc45789cb1856351c4b28d5d057e33fc15982e10f86342c45c8102810308d431e861880d301ec4ea819100d22a0423081fe80d3273c26c837f032224d46a38d8917be057404e800b16b206942478bf10756203c61d84b90522116c67b89d5078a118470789c718da202c02a80b1024a252414089cd188237b41bc852b019204a409983651aba313c121823709820c241b58727139630ac47c89710ad630d4334830d0d6a1acc3dc83270c5a22bc07588231bb2044c04082b10bbe01a471e41ff8ec21d9c3b580b112d6272a034c6a700d106461bf89c9139e0a44227845b00f611844ea84d9138e268c43c89a910ce202c02a80b1139a192c2958243046e272c4b8859f0ad6064417982ff12ca17242e687b90982053c39384750d6a18b42da419188de0d5c25687628207344c46f88e309ce35446b58d671b0235f40fb81f3107103e668b8d2d08a2139422340bd9c7a354c6b68d810e5207e40ff86db1afa35746b3407b93a2273c03d8367017a271c01a89d508c2136414882b513920afc3ad86790592243447688a3139603e4280873481f3029c1a740bd80f613644e389d1010b029c4e7836705220afc16482cd06ae028c49e407b80f602144e489cb0dea196a042ccf718da2f7c0ae809d185630e403d89d5113e272c3358b59034a123c26c89cd036e271c40587fb101e195c47c8669123a310c3fb88af19fe1f0c00584b9050234642638451092a0a245b689cf078a383c4e88d0b0522116c22783c900aa344c32589c917e223246f688df093a238c48284e71aa635b46c08085103e053c33b87b90dbe24ac6c4895b10c20afc3948d7d0e3a0b2417382e109d61b6c0768935023e37646a3812b032102164e789d1079233dc63684d900f6275444f89cb0cd627340db89c7101624746218bdf16b2069424787fb101e1fdc4578cff1a16344c46f8ded08b6113c4648bf1051230ac2308e0f11da1e9c05e81290e6a376404240bd80f6227c230890d1226245c4e389cb13a2273c3d388cf05220f2467b8c6d09b2275433589cd036e202c48e8c4317be2d640d2848f0ff6203c3fb88af19fe342c68988df1bda116c22788c917e2015432584b70ad630ac70783b70e3a03242958233060a0c644208dd9010a16644a5855d04b902162668d471b120f144e783c919ee31b40ae809d16b2069424783ab101e30ec61b8c51077a23e43348d0b1a2e34b447189591b021ca4348800b09720a04264845109ce1b846fa84f70c8a2db44e48495093a24144ad8d7d0db610f46ae80bc80f733dc5ef8b59034a123c4ea84d902ba027400589c700f624743fd880f187630dc25c8c51077a131404289cb1856124449381a70cd2274408189c9067e0e941d38679083e03e2081c5010ee2165c71e8cf7139e0f14707845b089e0f244e484c90cf21e5432d82030a0e1bc44e68c430dbe093446484951a16362417984991a2e351c6ae8cff0c4a0acc41f84e51ad6344c6c088df0e5235442758d671afa1b6c0ff40c393961bc406140f98f2a19e44e782910b2e1dc42b585010f7e03e4378871d119e0b2436f810287e7228c37f86210c7610ca101c6e70f7d021603d89cb010a0f7c4e8408593a233dc5ef815d013a2d640d2848f00f61fec4078c3b123a30dc62883bd18da23e433489cb1856124449388af19fe1f0c00584b9098a3464263845113aa383c26c89c708b6113c4e489cf079238f41e28d0b1a26237c47184e7010a38f41e283c70dd212ac36f8d8912b2360439484eb03fe1b6c6be895b120a127424a8c41036e09341798d471aba2332042c9cd188606dc12688c9092a0bcc24e8d471aba24146a88d6b094a36046be820301090f7e1d383a50e3a273c4ea84d9138e0a4402a89c9036e07040cc89cd0b9a02343cd82d185a20c4c49a80ca86d31a5424e420383ee07e2042ccf7075a237c6a88d671afa07dc0ff8393120a128a03dc9cf13aa271c101808513920fcc23089d1074a0e9c1ef807b024902164e8820313aa13644e38461139219e447689cf0522192c0588027019206644e589710ee215ac25a89cb0ad61dc44b8867911da16943ee87df06d21a1c1ee87db139a021412682f3107912d6092897302520c343dc865f0d0e0f7403380850fb620f2101c20309162742101c20313a1122e1d289cf138e009c0cc80548407271c4978c41139a02c46368e3d19ee273c5ef8b59034a123c4ea83c508c2383c26c815d013a002c148845b089e0dfc013864b13922fc46f68199075614ac4078237187612e46278281061223e433489cb185630d435988af040624bc4e689cf004e0a443258199016214ac11b89cb0dd225c42cf873511da)) (q (ReplayFast.packedGroup 6 0x1e1c208461b8e4e1dd410a40b7816e273a2a7c9a50cb5100e7018e3b0c350ffe2018a2307fd02de05b89c882c735d41978162816f02dc09487fd1c1e1fac4e98779040e1c7431d89d0816f275c4008803029e04744e58e0f0ef21ff43f589d30532153c10380b70c96271c31489d08c9f05d409085710c01192e44f89190c5e1df42fe85250d2e168c30385650bc516ae26e87570be90ce629b85ab0671153e26e854e85af14c416b438593961bb44af83848c8709dc090463f938e1df4336463b84c60a82314c4dd040e1d5c28e4627886a1a4a312c919138e00d44e74621938e198c3c245fd93ae18bc4af80fc8817257c20545fb8c5e257c21840c59c76031227bc4f713a917a647783db0f3d0fe65f889c9138e2f741ed88d4805300a41fc45b7896e16da2f2c24912fa11ba2efc3c51a9107ae0f588ae862b1a0c4e54017939e10d400a801706291726317875487631a6409842478762091a06cc51501b20482184cc350cae3144184456f93961df443845638ad6220c2ef43518552224c1a841eb834a12cc5fd88ef186e07ac49389ca8abb0d8c04d455b9232241a2abc5cf0f151236621848c84b3276412c89a307d1154e4e5856310e50dd64ea889306e905de0bb89c707b627222a8c23f036614aa297c8810d7d147621a85f6807f005400b8019007d141e4ea889313aa092425b89cd0af602ea27bc2a906fe147a1f8c3af07e238121d4c7950751092612489d489db16bc08044eb84fa0fa226fc37705b9136e15984e4885b247c40242e5885a0b941dc44cd86ce08f404d40bb8bca02ea0f8c56903e113262c688590c6909d613a811e88f7272c314842b01b611ea260c0dd086112d64eb849992320c2e44f830a8827106420989e289171c944ec448984f20bb223ac1db0a6111b636c8dfc88cf25c40c7444f86fa0d3a041c551010610ba0a8c151023909ee334827a82fb123c477817d101d111e3c9816a887f247c208443d913e1a32219c4db134a276220fc9710c4e15ac3b8872083ff07fc4e5440798c2069a13dcd1704f50ff602c862d03e10f7e30780c087a334b422843cf893a0f1c4e543bd8c7e08ba1dbc55b02850e3e61a86b286eb15ec207433393a2342c1e484ec86271e4433c82cc860b22444c0879d080d0a7e14f864a85b7243c143867b03010b46620843f139907662b782ac834307640d042cd8ee220d215ac9cd0f221b9c0ab42b180b21ea20fbcd7d03ed0aae45f81f68137026c37b42978e7a345a13dcd2d0aad094e6bf81f682af273431e874302ad015644d8054846f1b9c2a2847a83ff15ac3b886b483e31b9c2a2872a838f0cac4ae83e68323071c0f84005800a190a0acc7a91045055e1568a6d08d9049635988ae82071b2c36689e481f338f46f688e31ad6360439481f909e217f47038df50d223762069c57308a9021652a83e680f70a4437b405580aa029c4e384d9139e01541b3807b010a26a44e889cf0522154a065c1410755021602a89c709b202144e840bd9a5a20fa02ac055017a06dc4e640c99aba128a05ec07b017a26a402a89cf13aa13644e389d1052204944e589c90f22081406540bd93a2273c02a81bf03820a5c0db89cd1396275426c89c7139202f41ef879b0c9606642e6871d05a2023205ec9cf037e070414b89c70916009c26f405580aa2742040c2fd05fe1c744904069847a093202ac07b00aa26944e384d9010204946a38d8919ee2f7c0ae809d00162d640d2848f17e20eac4078c3b097201a448e8c3718a20ef426289cf0792113c22d89d5078a383c05e8069139201543ca8597138e1364040812513aa272c4b8856b0ee21b9c4b283850f520f3a05ec9cd188623243fb81a71aba19a468584c91a2e0acc69684e5107e35ac6c0872903f230ac24a849919fe344c46f8d511ace35f436d874b0d3a376202ac9c709b202040928069139e0a442278a3f08b601ec4ea8e0f18da015405e8ded0c96250c4a2893f019225744e782910c9627243cd80d30b3602cc38e85cd13960e142b587a9046a03e425b865d064e119c3a285450d1e1eec46340f98ad615ec4ae825308ca044c2a280eb0f761da428e8827126a0aa413d40d393921e6c4e7829112e6032c4e540c9939a310c06488c90e3a0ff46ec8d89078a273c67b8bdf02ba02745ac81a5091e2fc41d5880f1876247461b8c51077a23e433487f7115e33fc3e183c91856125424e83ad11be238c4ac8d810e521a4400584b9098a132422884e70dc237d427b895d0c8a2db44e48d470ed236244e783c919ee2f7c4e38d0b120a256c6be86db1bc237c4704839b05b6071c0f882ab071e380c7028dff09fa106c1e840c9939a12dc4a28489133a25744a189c9139e0a44227845b08c214ac0648973048608cc3b489cb0ad6218418c87b9108221140a780d30e4e1dec1088655026604dc485823d076e1e841d987630552012c1ba81030b11034e4e5856b12ba051441e80d306e61ea205eccf717be057404e800b16b206942478bf10756203c61d84b900d2247461b8c51077a13144e783c918da23e433484c900aa02046c489d5078a383c26c8e3d01f233dc5ef815d013a002c5ac81a5091e2fc41d5880f187612e4034891d186e31441de84c5139e0f2463688f90cd2132414880550c9602046c4864516da27541e28e0f09b2271c6858d171a5a) (q (ReplayFast.packedGroup 6 0x2722124c603139214dc1de415593361ddc40240fd8a6e272205fc9d7114602fc22c40f193a202c407881eb0b621a2432689c881e316c43c9857b07d207ac102820d074a19ac176846513ae26a44d289a113b20bcc4e583e70e8e1d041958655139e07ac1768205041a0e9433583bb022603c4034820905f2092438e885101f903c61768205041a0e9433581eb00d2275c2d880f113ae22840aa40f18162227c54987930af60eec4ec846507d20bcc4e587470e820fcc4cd89a111ea279419c89cf04921d7c46882a9139203c41d843f38cb6272219cc1790ebe273a0aac1eb0f2605544e542ed85da081410683a503d6275c4d283390786272a19cc62113961dc414485331002269421e42ed840a08341d2823682ab167c0aa82cc849324d40ba80da83ff234446b80f70b9e22543d241eb8dce272a049c9d30f8a210c3b4832b04920bb2034c9d1040a08341d28069139a15ec3c981eb00d227342bd87930126160c37389ca83d7274c33585830dce272a049c0a7040a08344eb83a500d202c40c08d89139a0a341e280931c1e0fcc2bd8c411bb21cb44be866b049225e44c0846f13b238f46a38ded06560c046ae89cf19ee0f2419c897d13b21cb4237830104920cac335828d066e07ac415850d116607fa19cc339023a1ee4296850d122e244c41585568673164c5ac81a50966027400584bf0c8a2db404f82dd1876313c63284c50b1a1a0468584cb0566139437085490d221ca46c08d6b107e34b468b8669034e1fdc4e4891d12321dd431585250d821a5a0f5c57b06722722049c20913ae07ac04989ce87e70fcc4e643318a1615da193c3c50b0108de4ec84b7055d01a64e8812d00c2017402c83a513ae0834104820503fa02d44e7829100d2272c28089c880d327641268069096e0bcc198810d03761a3c23b89d3064e1a2419583f704e217fc15f8237004208022ffc85d13910a3e114828e80d301a44ec4093886e10d44e48093138d0c966b983251ae90e961d289ca8acf0cfc210882884fb159c13e413d85c204f22bbc75b0c4a0ada2b0c92312261f5a1f4c60d111e17fa1d2c3e90dea27641d383a50e39118e317869687d30fa405980b513ae14141e1426984d20afa1f4c0b3016a269428289d887870fa44ec43c1901a0f0434a427d8c0e211c4a742498e5a25f423841818b6226a43f38248808327643f589a504fa01040c085770ac109264418893049221ea06dc2a90d7a1e2a068c0d101b61caa156cc07180a315c62c87490eb20f0a14ec7490d9104f613482bc811b04f414e808c811f0ab404784628d971fac4ea46c9878e1a544e68003101a047a35fc7eb0372274a353c19517e11a860cc8492889f0a44227424f8fba1f7c127469d8cce27221c7c1b7139630ac1c7468b826e1e621f4c89f07d104d64b8874710b6235c09a468785f6000c0b14469939625842b584688d0b215c3874683938e275c31789190c460b64260421384861e44109466b8e5a25f415743e992be0fa2325c2991031188e4eb862f123203f2310c32b12ba16e417989d28bf7090c3cd81d48a47148c08f42279232089a0d1c5cd034517262e489d681931b6c0648d7e8bcf15ec2f3438d93b2227c1c645ef92fa1572042c9d9010a0cea2aec7eb113e22c21eec2f30ab909864e985a511061dc42b5826107b9178e2f180398072273a2f4c79704e20ada2d9c9d300ae017411a87eb089116ae2cc8893051514a64e782930a5115d63938771042106560ca8c05013a05745ef8bdd1456301a2b6c72d1309107e378841e848f091c4e944cd852213322a7c7e70dbd14ce381878883d70a8c2d541c9839207aa23dc47b138d132626489d287fb01841fe4237846e272a040ca4d010107463fe81d08a031bd42a744eb8bf6275a172c29305c90ea62cb83a881eb1fb407a43138dce0c4a101c79304050c6e02f831a895710d43d341bb874e06ec32e42af93b20abc23743e993b2102454883e888d711ac4e6442d8f0e10b214fc3a5053d0a363f6828c87ab1fb4280416382c635ca16ec5e9139105f60be879e85a706dc10b4019803200540bb401b85ba006c1694349913e2092130c8631075092612483d513a2273c1a282a70cd6098413189d30ad6272a124c9d1139e0d14432886f054e0d2439a81290e3a092413043d58abe272a124c24913ad0d261a4857713a90d261a4834510de16cc1ea81ab0fba1f7c27584ab139513ae4e6868304990926138826313a60c344b889ca81271dd4310408f835609244a0846e8003024c4378001011e27444e78345054e272c2ba877d0e6a04a4311871d0d6a192c4eb897113a5024e4e680010fbe1f7404789d701260cd64e5862f0f561df42b64093868a0d244ec81b70499023e047833f0fba1f7c00080930eae275c48c87d705b20cd42f789d4866b1eac4e54093816602d42828092862f04b417d40938b6621bc43288750002023c05386c911ce275c049895f139505ee315817e8127275c31d86310126248c4e440938c16183412e89d4811f276405a80b30a09010627589d88003000438e812910de16cc39a808f012614cc4e54001868a0cd4000856b1395000634289d302f621d4437833f00820c5c19587df139e274400082f913b20fa43d589ca8d0b27444e982a70c96273a341c7ab139519ae38e81290e69192e13182608c77) (ReplayFast.packedGroup 6 0x504105810113522f7c33889d1008a2db45ee82211396080c4b189cc81471a9c63680a30501082e08089d90b322f7c4e589c90f5a31b414080a3032a2fc2080c9c913a205045b6876d139627642808c6d0502028c0ca8bf08147002c23284b8808b00445f88195001601145ee89c902662f7c09d814116da02643ca877504160d9c26686f7066208a44ec88351352274c3858709067101166368281097230ac61c4011852a00440ae84b317ba04dc0224011852a00445f884c502022fec0518137008a0b7461d8c2b0611028e0088281139231b426280a302020d9c4e383f905d6198c0a08c3b0612195c5b68c2d0406138c4a444338dce1e542cb83fb0866196a1fdc34f02f22752008c10100160a5425c8c3b08fa11fc14a847d0202002c25c8c3b0022003417585cd07f511fe4e382ea88fb0044006815d09662f742e68044820306545f840a3820211f408084b3013a002c14a83f918da028c01389c917e214ec5fd85af05ba30ec25c84c50cae0ff44ea447d850212cc04e800b097230ec3cf82ea88cb30ac61c4101852a04040a085f916d904062cc89c717ba057404e8101013a002c25c8c3b05d5040614084c518da26a41758c3b0612195c0808c2c87f312cc04e800b17ba05f461d84b9098a20841fc8c3688af1cd4488444d8fd6275218ac9cb0ad60c521a9c39d1209095612a8352879f0d9c14c834e86a70f3c24642f586a611fc1a7407788fa120c1a6406f80de01dc17a81b50ddd06a625d81a8884b00dc01a842487130e244ec4447939615a4439418b980a301c00c889d0daa2722009c013001a08a40c5444589aa0e7c249443d9096342c24f409b86ce026a217c45b035110a633a87be877b274c3f5854680ff0ef403f860087fb224c07e43fb938e01143cf43f78f561f6c44b89d9125e27321f9c95f01090f9e14c84d508510ef62e885e087771c9c3b78214876f0dfc05882f306ad0ec60c884e103410eae153886f06a50e960308650871f09c4294417f938e24640bf4389873e08da1aacd0b13a2092426588990cd10d1e14889ce855733fc155431d939a12dc18e43398a9e2752198c3670522201a191c67b0fbe16b218bc13905a90bb64e382eb93922fc41ed816a85a31f1c1a340a581f602942d141498db616440a4407d80ce01f421741bd837a0932152c8370929058e18b8162851f310c62542578446133c22284568493131c6858d16844b06941d542058ee215ac4b883fc838f16842ce86ba800b001445741818fce1ae20b5cbfb11dd05564ec82f30e2103e640484bc81ef04e40588739139502a6119824113c5027e4e987e705d500064ea89cb013e271c00080a8817f02b437240018b36276450a80b5016602c4000850504e605644e6859f01ee275a054c9c70cce166c4ec8a15016a02cc179850502b227343cd89d7123218bc4e7817f13aa15ec4e882f9126a06640bc85e50301027e4ea8c6d13b21a9c6158c39040a02a405980b50a0a05646208c4f139627341e38c6511f2029c5ac81a5096602c45b68645013e0b7461a8155115e1cf400584b903da166c4eb879b05e636244e7857b0562274468582f9017e0f2407c82930c5103e649a84cb1a2e06642e680ed1c1e13dc6ae8d2d0bca18d422886190c7a1a1c41b84e5038e03e2054c9cf13b202a417c89d0815308144ec80a9139a05641d3871c81bf275c31680df0ea61d3432a843080a301443cd85eb1126179a054c9cb13ae1ba405482050162166c4ec816b055e0e9c38e420d86460e22054c9d7139e272c2cd89d9036e06fc4e689d50b3e02a417c89d08153066405483b7024622840db89cd0f361ba42cf889303860ac405683b70a3e0484104c7c50f6e1172102c4d913b107fe6278c6481ef05644e689d901ee1aec29c82ae83fb234c46c89e483d71e3c3d189e482d71e6c39684b702d6275207bc9d50af603da0e3c2d10c3903de25b872d112603f429b879b0c321ba407b41818d3218620b5c8930af603f430c853701ef18f435280f682b327640db823682ab27641c782370d6503f63cd816a81ef1e6c28340f180822752077c04113a903ae6028c070da61b5c4f240db809a272c3b887db0abe18b41fd409384e20af2034c6250eb60cc44e74041939216c40588093139a01a41d289d7041a08140fe8041046e14044e540bf816a0a3c38e40418f2a0ac44e689d30702198411a87690a1a180c09089cf0f72274429d8537025613dc13e829104ae01043288201096e041c0ea40938b62081410689d7074a01a40f580f1016a02c405f89d3016606044e880eb0f26274c14680db13a60a343b48093038e25744ec823d139204a43d940db82ea036c0778971139503be2ee80f713a604a44e482b101dd03de11e82a506aa0dc40ac89c881df14dc11a8817023903ae3c989d30c061da44b889ca817f083407889d30fde0e9410287eb13b21794058879303d601a42d88381077609240f5820d01e2274c3f783a5040a1fac4ec85e507020eec23782250b6201a405880f113a60a343f48a8f041a0e9410289d70fde071c3f589d90bca07ac1c083bb017e225408987e701d603f446b87930af60fa4290878103fe19540aa40eb93a6275c3dd82a913a2083410281c7016608241fb80eb054a0d0c4e540bf8af61e2c223844d02ea03dc07780bf01fa0472112c22f044a))))) (q (q (q (ReplayFast.packedGroup 6 0x191415240c5878a1b7406246c9913e1aca1f8cde307e116765ac859c86fb381c1be44418da211021f8cded09ea37c470484b103420fc417b46c1918a17cc1e046bf8dba187a35ec6dd1bb2187e6f0860f0d5e131c30f401d85f6058c00e87848c5313cc31446b985e21732359c9190cce2432357cded09e918966f6836b0c490ec62588e0307611a9e14c89728d333624313462b9aba13a46b386030c4d15de1da85768c3337b41b5862a885310a432b44039be20684704861886fb183420141a986fa134c0d44697913e156a1d8c3af05ee0ec224cc49913b100264bd80088933268c3fe831682c309c44eb862f12be1262035c16100d51a4644f83c30e6e156a347cd510b02237a344c71f13b1198627c86608d030bdc0d046519022383c328466f933219ba267c1f50fa90cee267849b0675061e0c381208ceb383c1cd42d983c211d20a8c73505b20542309c9d71142184a338cdd90b0d054607f81508cdf22043bf87068cd337b4129881109ea15bc0c883a50736381c7048dfd1bfe16346f8841d1bc21a1c1c944a18942128a263cded1c0e38246fe8dff0b1a37c420e84c68973357425c462b89e218aa314c4f90c51198630c81a08cb7139c1e686268ca315bc70386510321188627a86208c3f13e430f465187360e92326c6af05ed18ee17b8190897313a46b386e1097213c4394862b89f22044314c1a11c0e1862313c6e10e52189627888110c4313e4703861f832218661cd82f683e7072c6bf81f2872735f41c944fd89fa3812279c74b09e5183e3a58df68c1b1a4427946039ada360a274cd6b09d112e66b58d828017002c25c44f99c7613e2258ce3b09610bde71d82f68adf38f427c43a59c7a0bda0f8c05703e10036006873083a31bb40e841d983b22732028c56f1395013e3ca83a4809b0134027805083a7074c4e641f5876e07d224ac49513a10ede0d283b681a70a0c06945838566139a28ac58111bd11ee2a6851508f604820f8c05f03e1155e148892884d3273c1af826881ab0dac06a82648a5f11b42c181870a5d00de01b866c88eb11d410044918aae124220bc46d0b062792093c41703c2049a250c58109410a5662c829518ad096e2b8825a8bf3276437a85f88a5f37f46ff846d0c6a236c2dd41d98e8a0762257c9a90ee6245c2974493895e124a157c33f113e0aba300c7310a09065e20d829d032d17fe4d4854e8983275c4e38671123218bc31184c085df0bbc27645f9934a0f0a2d0cc430b4117962f2849c834f232c0d345e191be12420d3cc43189617940d341d192be074224ac29709290bb63ea82ed09d915be62185e11399138667f856e848b138412245eb841204822d0c8cb0b4110f61948176875b0eb421e45e7892e0cea2f1c0350bc515be246856e8bc330ac29e85e08bcb30ac46245e189da0bb43ea45d18c4e273a291cbf1139201141df85228b63011424345af889a254a243cbf113922db45ac8645077e121a147c9cb18561bb461a828e8b5b316438989ca80f70bcc1af807a898f131c6f04495817a187c24a45a1989613b223eccff08f904f609e89ce8b3b19141e043f386560fca284c50913b1164e2cb8094890f2db424385228b0737f446d8dfe8b03273c1e489d08afb155c2284577834a0bac5ef404597e201122b7c4950aaf342c68945498b2e143a29cc7270ede0842107c2430f2a083a291c8cb0be60eda285c62f13ad06960d2880f17e20892283c41d098d13b661589cb0faa11941e38c431189138614889d0899b0cac4af833a898f1b6c3438d7c897f2db432283be87ff114c1ff44bb8e4e15f41a044b393a625c422443d987b2168a11dc3f90cad074e11d81dd00f2074a0acc9d909ae056224fc9cb0ad625c42b74045808a2fec40782eb17be032a219c3b711962f7c1ed89c88147002c1fc84b90cae028a077c0ef08651256697883e892334bc47144519a5e1142247cd2d11c5092639e8248891b1cf468c447f8cd2092223ec6691a31069e63181a688cb318c4574195832a30e2214c1951875027604e8c3887f3027461d400b813a002a0fac1f509210f060fa8494876f07d461b41a5834a123a1dac1a509650826104811c8753148c4e843a58de210a20dec1bd13b1098626c83b681b709844e5409b8522026a029c05301b503de26e80f686db19bc4e7424f951a093a1a4c7fd0d7d05f60be89d8862f1f344ec425786da095a184c91b1332221431d42e585ca273a07ac6eb01e90a5602c83a48407224c352887a802333dc008418599ee00420bec9a5069105061108316814723e40c24045828212ca008c9cb1392274402282030022028c28089d88147057404e876d16da05040be80a3187613146158308802301140ae809d076a080c022815d013a002c4e88011139630ac61c84b9098a0c2414a83a8876b2db40a0817d014630ec2628c2b06110ea64ec850113910ce606682dd80e6030214ac2dd13520a544e68c4313aa313c63282ed11de2fec5f983a90de61bc4148854f13a613641ee42dd938e27241108313139a08fc0db82dc85db1d2400c86e307810b7626c83b5099a04cc1764295935213b2105c74504f9080e022815d013a31b41018280808b27441488bdf008a12cc04e800b05d630ec25c84c518560c22101c00b097230ac61c410182c2183c2d540a3801630ec25c40458146) (ReplayFast.packedGroup 6 0x2db432285770146140c4e48cf7047623e423f81ab1a161f841e88291002e362462189cd078a37b426e8453086a04e42fb82170eae2fc42d8852b042212fc00c82411856088c2c886cd091e139c37084ad120a256c6a9860303ee1b744088de11be20df46fe836b07ca0b8c26f40518c5e24641398640802f001c4ec89d50fd6094428186fd0a9d001e4eb89cb13b2023444f8e0f002e273c6a48c6d13aa2d641da83c30dda1bf437c805113a235246368b59076a27644ea808d07861bb42bb80a3113e33dc5f8842911f211fc15989cd002e06ac11f895f1c1e02c44e98ded139e0a441bf80270d6e12f40a489d913aa023444f895f07861bb44e680170356202c05889cf05220dfc35b881312ee25ec1e48d4918da2d641da857701461bf44e48cf717e210a447c847f0566134c2688c430df2383c4e9835f0e6a0cf43ad89191226245c3fa836d17be078c1128d0b0fc230ac14780bd0faa02bc2c88d510dca35746b388930b3221ec43f80eb13ca2314003849d120a128425181f901be37620a4cd890aae04340108dd9051e342c01f88f7097207243ea4051938e2f7448c877d0c5e069411d80a311f22724333833d070633dc4e88d0b007e0d5439a81630fc20f241598d89017a2fc46ae80af0aaa089402881490a29072648a826903c5037e2018619064a0e4a064c9d912fa1bb41f6408d802e274c4ea89cb139e0a6426e80b106be27641e180f70e72271c09d842302c21c6c31f4017802e272a00ec2630541005e4eb89d5139200744e38b590c8a2db45ef83b718da0ed42bb83f9104223e46a4800b03da0d5415987fb13b2342c4e983c30dda310c00c8495015e03246a48b59076a2db4322857707f200745ef83b71042002c63688f903da0d5415989d31a1627243fd89d913aa0f0c3768019092a02bc62181ab138e07244e789d105220d7c26e8139052635746ec83a30eae083c5f88c2b0b3a12b430e8d510dca073c0468b5916da19142bb83b70ff627644ea83c30dda0064621859d095a18746a88d670df2257c14489cf13a20f246858ded0ffa224c2cc86310e6a33dc00b890500120ac44bb887b03ce1284251816310fe2214408839301d607bc1f8408d84560d3c046802f05961742064ce0f0b22354437280c913b20f0c37c889f12be0a243fe88930b3218c439a800912ee0cf443d8913122e21fc12e85cf0ef61e3c29082b10dbe14dc104812101be117a064cd890a2a35740648d67120a1b746b98d75065e213c194885504ce0a742f241c993b227344be838d13ad00764e48d0b16b20ed45b686450aee0fe40058d4918da0f6c5f88523104223e40f6835505660f6400e89d71a922d641da8b6d0c8a15dc1fc85231042002c63688f903da0d5415989d31a1627245f884bf039227644ea897d071a275a0e4c019092a0f644ec89cf02c227544e8835f1bda07244ec83c30df2246444f895f0cce1df414489cf0ffa224c2cc873509320c24004887b067a25dc43f84350a520a120e4cd891aba105c70785911aa218a46ec401d97ba072424a80af13ae2d641ed8bdd0392199c4e989d9139e05843be89d105220d7c6a489d51bda257c44f83c30e3218fc32486ed0df21eac2c8826b00721c6c00e8c431aa212f415e839d0dca0b9c482889d094a07dc0fc86251c1e156c31087dd0dad1896148835f027a18bc48c84210a26188c06e85ed02561ac42c4441785220d7c26e8139086a0a4c3ab82d502de0ada142c28508c50f664ec89d5139a25f41c689d685871b0c36383d8831b1fe4161410b8c4a001c20b40a58d8e2764365862f12c215ac35c818d0afe265c4ce80a5021625ba149c2930a3900666218c4b139a16843ea89cb003216140f3435383160d4a293c6c50a4e118a30ac6730e310b4630a82d106e6120235cc9d9113e1b2c2844687985617ca279cdf1076313cc1d846618dd219821b0c22306c20b5435c87c88cc30cdc104460f93b2268c1e1441d9a261072202cb5916da19141e043ed93b20fb420245158e5207e46ec84039bc2183c35784f91bda100a00dc9d11bfa18d444e83e509ee006a20ecd491aba275428a8dfd1bfe163420e868687db2a541f642a185e20a82314cd67015e1b943708729102213d426386608c3f1b946b3861e8c43242431084e30c511bc65ac864505dd1bae6218b59034a2db43fd83b70dd51a3e1db8c4a8973352467f84e11a261a3c25c44cf8fc233fc26746878b021a1c46f8d510aaa359c39481f90d7909664ec86ed12be1ba412c461f8e52187a2efcdd913ae354c3728d670e52187c36e85df019115ce4ec895f0d12200435d44cf9a261452256c49d055a0e72177c2ef07b60ab45ef84ce88d727342b9874508d5111624b84ad08891bbe09980808dd7312c0024493892e124a064c4a501911b964ba8602815f357427440ab815602bc28244a18942094a22fc10308bd1b8e5b685b08dbf224c28f46db84520d7c1ab45578452155a36cc2a309ba0b1a34cc4e313461a6236bcd890db9145628a83268dab0dfc2ab464d9b120f2424784e70dc213c432646d3813a002a326c4f903423574326462b81620dfc163437b9a0212342be832706660dea248c57105150c9e24884e90c4e18ac19385548da30ddc1a7407b816201ea366cb590d9912fe5ac84be8d9f216409045f3918a17cc2ce46cd96da)) (q (ReplayFast.packedGroup 6 0x310c2718ded19ee33fc246857d02e631b40468b59076a2db43228577047623e40288bdf076e27243fd801913b227540578cf719fe123405182490afa37641e280051346362462189cf0792138c6f68d5d09ca1b845f881c9052203f409c84350526046c1d18757005e003436c82cb0d2507267078591091e0c9c1a985de82e7351c3b484e109ce1b840b98e0f17e216446a883cd0cb61ca40c586bd073a24c20b9c00513b2268c6c489d5015e0f14636808d16b20ed45b686450aee08ec47c805117be0edc4e487fb003233dc67f848d014609242be84e109ce1b844e78c430792138c6f68c2b0d822fc425683ad1aa20f34394881109ea342c482895b0dba131c6f084b11be206441d882f71bfa37fc0c583af083613f414e81728237046c1494051939607246a38c6d16b20ed40468577014608ec47c89d913aa00144cb899d152e02bc67b847f05661fac4ae8dd913920f144e789a3052236242718ded0ad60a243be85c5090209c40f389010e5e01420f3ce0f17e2121c25f801919fe13840f389cf0a5e132444e85e306e222920f3c65b066635420e4c9c913aa02bc00289d9152e272c0adc91912ba0a243be862f0bfa120430986390a1e146c090852504ed02e64e3891913b225742b580170efa18bc30987ab0e4102be00289d91346274c6a489c902b6271c5ef80df1c1e31b40468b59076a2db43228577047623e405183b70ff6006412482b309c637646ae8d8913aa37b46858495015e1b8467b85910172133a06fcc6d011a2d641da8b6d0c8a15dc11d88f901460edc3fd801904920acc4e7800509c627346ec829101fa35741af8d89188627546f68139086a0a4c68589cb18560e8c3ab811b092a0f0436c8207089e0b54017800d015e0ddc10e822317e20b2c370836b095a0b0430e83031aa235cc3728d670dba1ca448480de82b7272400289d31a9231b40468b59076a2db43228577047623e405189cd02b62f743fd83b70032092415989cb016f199c48c8d5d13b2268c4e7835f0522362454b899d132e138c4ea81610efa18bc31f885d0c9210ac67b80390e360bec36186c719fe138427285550e5207e40e489d902c20a441af82bd05ce2274317895f123237b431284210a2637642fe872d01ba17b4313828307fe02dc24441c99c1e1af46b383331aa1056e4e589d9000a02344e689d30292383c6a48c6d16b20ed42bb80a3047623e44e784e3134605841aa82b31a160d7c1488c43079237b46ec8cf7057e1f8448a80bd02b61f546258c2b1869056e0578d8919ee33fc20e4149939e058420b40fd8166004a046c9d5011a1c8c4e5408d811a275a07bc9d90dda102a046c08d1395037e6f084c709e503263cd877904d619fc29b8178818b35241598d0b092a13a4370861d06f602e66a88dfd1bfe16346b385070c3d02364e989cf06be276400284e3011a268c4a4408d93aa276414489cf052200144e9835f12be1a243bc87c9134619fc15489c90ae614dc07e4005800a272a003c5e9089100164eb8007000a27544ec87eb0a061bf44e389d513b21fac31782511232190400bc9c70efa1852002c9d113b2275400387eb12c203244e689cf113e12f428181ab002e31b44e4808d016208fc07b880b004e1344269800506fe0a444e6835f0daa155c183810d057e185c01082e705c2100423a400596b215dc5f88dd91a8e2d641da89d513b21fac06480a30a061bf444f8cf7085223e423f82b312c2383c4e78291091625dc4bd89cd097a06ac12883c51bda001405c8050800b2f7c1128d0b007e1f840ad864d0b220a3c002408d939e0f246368b59076a27544ec80070fd6032432285770146140c4e48cf7047623e423f82510dfa122c4bd89771a161f841e880171b120f146ec8149011a383c05c8bdf0dd6164424784e70dc2037c6ec80171b12275400383c5139e0f246368b59076a27643f580c90c8a15dc0518503139233dc11d88f908fe094437e848b12f625dc68587e107a2052404680b917be1bac2c8848f09ce1b8470789fb018a376400b8d8913aa001c1e289cf079231b45ac83b513b21fac0648b6d0c8a15dc0518503139233dc11d88f908fe094437e848b12f625dc68587e107a2052404680b917be1bac2c8848f09ce1b843fd8e0f0522310c6f6835f027a35742aa86290e52354c408890509ea13e40d082f70736381c6fe8dff11ba0a74343849c818b351c6a883cd0189037e06f8d471aa20f34062415b9bfa37fc47b841903a6008429883eb07de056a062c729018a35746b340b9913e10b43be862f12321acc320892300ea019c43e408d829237644e789d513b2001c3f589610a06227c4e482910dfa06ac128856b09ba10d409c808d11e617dc5ef85c90eae1df431787b9041e19041b983410a6e148405c82d0829337644e783c918da2d641da89d513b2001c3f580c90c8a15dc051889f0a06272467b823b11f211fc12886fd1a161f841e880171b120f140288bdf011a1bac707833d0b221d6c24784e70dc2037c6a38d51079a1ca44ba80c481bf005c6c489d5000e273c1e48c6d16b20ed44ec87eb01922db432285770146272467b823b11f211fc68587e107a21bac2c8848f011a383c3fd8291188627346f6835f0fea0db46ae81e30c52354c482849d185617ca046c9cf079231b45ac83b513aa276400387eb0192) (q (ReplayFast.packedGroup 6 0xa441bf80b110a602e470787e7013a275a067c7ff13ae02764e983c516b20ed4615809d078e07fc47c8d0b1a8e12542aa86d303da0d5415984e512e2127c3b4831b0b222f7c0d78d51044a359c46281f7093a07e448284a3019d034601989cb13a603144ea89cf13a20014068837f0522272405888530ffe275c3b889d30ad625c410280db1046071c43140db93a625c440d40d193a6272c01986e713aa1f9c06d897113ad033e3348dd8818b136400240c38d9e274a05cc39f052502de4e989710fe210e2055cc2b16b22f7c0d28c35138e1bc44e54087804e08f41a54063810e1762019c9d51396001426c89c9000a274c4e68033036e27441bf89cf0522018c40580b110a608fc4e3861b04da04ec00389d680c71f9c031403393aa00cc4e84007938e274c48c8971000d00ce4eb8033138e2724331837f139e0a443ba800513a6010413f89191396005c4b8841f045e001a029c7b9096500ce00289cf017200cc4d4837f0522266c4d089c90cf2274c020827f0ffe272c02989d680c70e0405587fe80a71dc44e9856b018625c418c830d108a21043dc865f0bb6218c411883d0c5a040c3ae83f70682018c06784728067275c1bf89cf052202e400289cd096e274c4e589710082009c11f81b704fe10bc01980050172273c4e48679052203141bf89d3008209fc4b8856b0ee216943f38563095e207443187690636048431680c300a60d0439a80e3016d00ce1a583210ffe0de417f82fd047a0d940c783e30a0a173407685b7063a08740dd8079033a05a4019811e818b0e7c28e40b989b2001205bc6ab11d902be6028c07035a06c2046c9d912aa25dc1fa4005800a272a028cd5d03e5011e39a86df04e617aa021c24b10fe21ea002c9d7000a17e44ea4005800a2742006c77d0a4d001600289d6800f274c2b58189065a08e2002c9d9000a138c4ea89cf13460a440038949069618ac1b8877913a625743b4831b001a271c05c89c8801b27544ec800509c6268c4e78291000e18ac4a4837106961de44e9895d06361da41e28d4706ca01442cd802f1b12023462189cd18da2d641da89c91016009c2a881af139630ac0d581b50236010c369858b072235747078cf717be0a045f885770852089447c85a1118a11fc67f84e10566139c2aa872903f21af46b38d51075a127462b81df03d20a740e283cb008d001e4e580071392271c333891913b202bc4ae805114de16542cd89cf000a268c1488a97133a265c27189d5016e18bc3be863f06be0b1c0b087330c7210ac3098039057a0aa436186c705862054174812f04b9001e4e58dd913aa02bc1e2800d1a8e31b45ac83b5011a2db43228577014608ec47c8cf708fe0acc4e489d9000a138c4cb899d134601442ca801917be1bac27084e719fe1fec5f887eb12ba1da46c48c431bda1b8461586c1095a0eb46a883cd0e52031400289d9134636244ea80af078a00346a38c6d16b20ed40468b6d0c8a15dc051823b11f233dc23f82b31392138c4e68997133a273c14880510b2a00645ef86eb09c2139c3708ded19fe310c5f887fb18561b0425683ad1aa20f34394881109ea166c0178a97120204e421a829305aa0e84393821d0446001c295824106d6381c258819105ee0ebc7018df11bc21b746ae8d66818b383c32d86bf1bfa37fc0c58197094900be148835b0da1001e2b589d912ba1fac4e781ab0366152c0a2802f06e6001c41684c280331fac4ae87691232199c3be80190f721f3c28685bd0586118a00cc56b066900364e480af18da02345ac83b516da19142bb823b11f2028c028859b139e00144ec89a30522362462189cd09c627546f6835f01fa0b1c3e4844f1aba0d841bb8dd905e20c1c2e68bf1090e0b5425f821d0032272c615836b04921b040628bdf095a0034707837a801b0a4421a829302360e8c017800d05960b02062c16f02e20ada05bc9c712321fac4ae87690ad61df4317869d0c7e10ac2a685bd0f9e16d43dc87ab01a102be636808d16b20ed45b686450aee08ec47c80a3000a27344e98d49015e00144ec89a313a6138c6ae8d4918da02345ac83b516da19142bb823b11f2028c6c48c4313aa37b46ec89cb18561b8c62589c917e21b342328249016e31b40468b59076a15dc11d88f90146310c4ec800509c601442cd89cd139e268c14889d301fa0d7c3e482f10b9a0b5461586e318961b342328249139637646ae8d8913aa37b40b7817102c205241608e0f122a127406240b797be037c2568e0f018902be4e38bdd0ff60edc4e4801904920acc05b89ca80a301446ec80af13aa276400284e31346273c14880510c5625241b8834b0ef2274c4ae831b0ed20f146a38365011a273411f80b106f20dfc6c4899d132e31b46f68b59076a27244058027035e272c61581ab036a046c2b586d30b160e446ae8e0f111633dc2178bdf10820a040d2823b11f211fc15984e50dc22fc411285a1014a1554394810b0d3102e633385a302fe18bc4e540af93b2001427189a3139e0a4431589d30172272a052cd0b0929014602889c913aa02bc00289d9152e272c4e38667123227644ae80170efa18bc27585fd02b6184c06e842b0f5609f43a780a480a3272c6ec8c6d011a2d641da8b6d0c8a15dc11d88f9014601445ef83b713921fec00c824913b202bc4ae89d50fd60f1400289a31b12) (ReplayFast.packedGroup 6 0x199c3be862f09d617f42e2811d04d6003406e80d901ca25040504051913e272c4af8033051227242cc889313461ff403f803319ee16644e489cb0a0231b444f8d0b13a202146218b590c8a15dc00289cf02f200841588c2b0a7a01442c786eb0faa2f7c34a89190bf901464e489cb00660a242cc8893139e001404289d10a0205e401082b10dbe059c6a48c2b18da227c621810d0cce19ec33b8bdf0e6a1014028820906d22412086c9c9139600cc14485991126273c002808513a214040bc802105621b7c0b38d49021a05a44e489cb00660a2400280850a0216644e7817900420ac436f810d17be31b4621864516da2d646158405095a2fc20b4cbdf120a014203fc9d30ad6220c2a7881d06361be40b385af0c1220c403f41678ffa268c4af81810fbe1f7413b823502421eec3c64051939e27441e48b59076a00cc3228b6d0aee0fe404286571392272c2808c6d11f2342c67b87e10bc2042c3728005185618d46ec80a306aa13646218ded011e12940e784f11aba128c5f88253102205cc0558e030b0e0e4c19782fb04ce0a54028410d9346227c48c855b0bfa1d443ee86428043095c17c835f05e627340c784d9036e0a4425b82430a5602cc05a871d0b9a1414086865d0432124c2fd802102d2059c23a82b882f3268c4498599113e271c48c86670efa18bc35985fd001a10ac3c286a30c9d02564e3862f0cce1df448c842b0d8e018c42e81b71126166425b82af0fae2494351869f0a4202542e789670c4505c64e38919023105be1ce849d17be188c34a415b9b12260c48441459a9222f2031c96d00c504560e58051022903261e28cf709c2342c061c5550b1e073c45e816e817705c40c481450322056c6ec84fc810b275c01989c90f36273c061800513a20be414884d905e60d7c04280bb010a27540e889ca817724d429f89d50552166c38e857b12fa04a406483850175040e45e81028187030c4eb411b934601343824119938e168c0bd81208207359c0b986dd028a161c0c88e0302b5030e01989c90f3627444e9808512ba001422689cf0522272c376856b0dd227542bd897d0ed2082c06180f58a8a048431e873e818714d415885c70b360dcc154827f01b502ae0a2815b032102264cb842c810b00144e789d1023202141cf80ab0526271c06182f90d4e24d417989d5016a0aa44e5857b0332275c28580170111030e4eb8119000a02141cf89d313a2273c149849f138d02ae4eb89cf13a200144ea89c900660464042839f0526011e4e5859907fa14dc4e3879b0b3e1df4374833710ba011a047cd5d027102164ea89cf13a200140478119010a0a444b9804100022722042c9c913ae023c08c8005139627542cf80330af616ac30585990f360fa404e804d05620bcc44986e90d7602b419b80e30d4a05d42a281c30c7a18b41f98085045a080c4cc81fd061e116408180e512f21032047c9d713a6127c01989c913aa342c4e983c51a8e04644e789d107922d641da864516da15dc1fc800b1bda2f7c0c1811b011e165c2ca859918da36246ae88f903da0d5426d89cb185602ac3748971041603a41178769035e2fc412a408f8066274c4ea89c90f3604644e88005139e0ac407a89cb0dd225c410580c30ed21fbc04740c396b20ed4019864516da15dc1fc8bdf0236002c4ea89cb19ee13144e483c7185607d4203835513a60f146a389cf13a20f2468587e1017a160c10580f51b121e6c1588183023237b409081af040a31b46ae80ab01d209545f8408f93a625c4148857b0f362a3c11781230a6e05e41d98343016609c43dd8505053e04842a281bd011d017e4e9805d00be13dc42980c2811f18f404740f5806627244ea804d1396274c07a80b70d75065e3f080bd0aaa073c278815703220e940b988110e5207dc6c48d67135222f4636819a82df359c27881f70ca103a60b780bd0aaa1ca40fc88c3117a359c36e890909ea055c074819082331364002411584a6242427a8157034203a61d286710311006e6fe83e1003502264ea89c70efa275c04483f30cd615942af83370b8a1a0c07280e90819011e15880468087045408c8042831f116c12081a88313382433a41739c0e19d20b8cde31be105be680848c82b7383c1eb41579c1e15ba0a4ce0f09f1051670784a882770f44274413988a213a2098c2b309d104be1e884e4824b0f44273411b876e2082085c8df1aa5031606282ee81c702b433040df874e1802031c99900c502e626b80b880f7136403d40d18676276204ec99f0139002644a8008819f246c33740c58aee10ca019c9cf000a00cc062807b13a1031626c8004816325544bb8952813b2494182408987e61ad2043c0010a55018e4428917082100ce4eb89d300c6271c24f803280c7274c01989d113aa272c04e80cf139e0014062837f052202c442989c9077a0a7c4eb89d3089a15ac4e7829101620dfc4298961125e1bb401381990f36055c11c844310820c6c3e781d10bde021c4cb899d026615d418a84690112018c45d88b70e8215643558130819f258422689a5051a1dc434688ab0a6502764e7800513a2031406880b91c1e31b401989cb13a627546ae8b5906fe0a4449780b11856310442989c917e215dc61a8125019e274c4ea8d5d01a231b45ac89cf000a03146158033139624bc62089d10aee30d40928bf11392)))) (q (q (ReplayFast.packedGroup 6 0x115a031c78300c5021637787d280ef155437283c50289014e02989d280331b8400c405f85b2075202ac6e10e5200ba028c13109b613846b98d75065e10f42d040418c0e124201cc18d13b100be408860d005d00ce317817e805f05240b986808033155427887290292204400c401b932e245c15d401982e618ea003c9d312e21da4003400592e2275a000c001000a13544e4800500020e7c04289cd003212dc4e582f3139e0d7c0db81590df6275c19582af13a20a4c4e3850b0036199c3be83830c7e00e4294862505ce184200cc005010a273425b8001073e06dc00c84d708e20cac1268301139200cc4e789d513a20a4c4eb87691396001e4e3866713a61df431780210c7e001c0bf85710c0e09f444488870b7a0384363847900a20a2a00cc9cb003227244e9844d13aa02244eb401b84e2246444f85c88033273c000800501722742000c9d50002275a005c2430f2a14aa000c9c9006601dc3ca85970562001426c8085139a06dc00089d3139e274414880410016006c31a838100bd002e00089d3078a342c4e789d107922d641da80330c8a2db42bb83f9010a195c00589cb19ee13142658d47000a2724017801909b2357426d80551b1237b46ec86e109e2055c0c883a502e620443948555017a1f840438bdf16b20ed4019864516da15dc1fc80850cae27241ed81a7077e2fc2043c3b50aee0fe432b8c4303061a3c0d382ad080d01de02a802f1b12342c4e789d107922d641da80330c8a2db42bb83f9010a195c00589cb000233dc26284cb13a60f146a38019139200146f68c6d09b223e46ae87e109b602f42aa872903f22fc425f807709ea055c0c883a502e606240c585a11bb201fe2c788df116901de0ad88bd0b1e30ac06240558002274c4e589c90066271c00b89190cce1df4317842b0d861b1c02a87950b2e0f5419b80770ae2181c23c85490a3e0fa4444805080ef271c3be89d312e2130202ac9cf13a20f240008cf71a162d641da80330c8a2db42bb83f9010a195c4e489c707b62f740c181a70fc2274c1e2800b098a132c6a380bd024a00140178d890032310c6f68c6d09b216846ae80e9073a2fc2028c89513c900be00089d31396272402789cf000a02144e689d10032272c00080331392274c3f3897111060c6c2b580fb0042376425b81b7005e06bc26c85991a160f245ac83b50aee0fe432b800b19ee131426583c51a8e37b4636852b11f2090c3f082b117e202f42648d5d097e04942d080c8809f26a41ea804f0bfd00be26c8345016a02cc282846e8043271c48c86670f61000600c89cf13a20a444e4800505e60d7c010800109b203c41a64001800213644b9402193a2272c4e48085139a00cc00289cf0b32136404a8021000a006404289cd139600cc4e481b7096e055424b82f301a2136404a89d1031e273c1af829105f208dc1d3871d06ae0ddc0578d5d18862d643228b6d0aee30ac29e8dd9055e16641e48d0b076a0fe432b800b1bda00bc3ca867913520b3400d804f0de633dc2a78735098a35242ad856709962f7c1b687f5030610140f18163034e262426d80a5018500be0028019010a27344e58033139206dc25b8155092e0bcc06884d9012a27440c789cf06be0a4417c8237074e1c741ab8377015e35746218b590c8a2db42bb8c2b0a7a0abc26685990792342c1da83f90cae37b4636808711f2028c121823301520d5400d8bf1054a14c421d846502de0a5c46185e1027615dc29e8dd91a16274467b836d057e1fd448281e304e20c440b1810b0b8a35242aa8d6717be065c0e7811480430ac43ca8020803337644e489d100a201fc4e5895f000a274c226876900aa06bc0198089139e0f245ac83b50c8a2db42bb83f9010a195c2808c6d11f2342c67b87e1078a028c1aa8d47017a04946c489cd031e13640db8009188637b437080770b2a166c295802f1aba2fc41198555097e1ca42d088110b1e13d445e8d670dba02ec2c384a70312128c05589051c060e741b58bdf027e006203bc0511b12273c4e883c916b20ed4019864516da15dc1fc80850cae27244e5850118da23e4685807f19ee1f844e983c501460d546a380bd024a1b8402a80d912be00142268769035e022426c8c431bda01dc5ef86eb0b1e22f41e68729102213d405086dd0176129c5f8839d120a357425140778efa120202ac9c9139601fc00289d3089a02242b5895f00120a244e78291010a273425b8847063616cc0728797111209c43dc85950b360dcc00c82bf00aa053c03b827f07160b142a140e5800a274c2268085139a06dc4e78291006604ac2b88607108e16cc145879704e20aa414f82bf0cfe0bd438e82010906039206cc0511b12273c4e883c916b20ed4019857707f2021432b89c91396140463688f91a1601fc67b87e113a60f1405183551a8e02f40928dd90dc20014226895f0ed213646f681af0c6a13c46ae8bf10aaa12fc39485a101b1039609980ec81b320442c78102814335746b3408992be1da44e98009138e2464333877d0c5e0224006842b0f0a046400386c30d8e05d42b8847912dd01fe04289cd1392272c280818f000a13640db889f12be0a244e78291096e0bcc1af82f906b203f449a8973055202d438e85050d4204a42db8493093601fc2e682d30cba104c29889e301e610ec3b2407f913e257c4e380171232) (ReplayFast.packedGroup 6 0x271c003806100ba0164333817113ad00364ec89a3113e093c34b4007801e275400b89d3001a1c8c4e889cf05220cc440c830113aa272400389d6801f005c006800f138e27244e9871713aa224c2bd879b019e1f9c04e866713ae1ba448c862f12e202b4309815101fe1aec11a80e10a6e0dd416f89230c0a25e41c380c8804316a443c80be802f00344ea89d1014e008400689c71392275400b89d6804315e40dc89d90d12257c4eb400f93a20a8c00689d51392271c33380a7139e003c1cf803713a6008401689cf006e27544e489c70cce02cc4eb402d90320cc41e7830105fe0bf415486590f3615ec4eb89190c5e25c4041823505be103c13c83870e5a17c40908545022615a406c84bb03b206ac1084021939e27444ea800d004200dc4e989c7001e0e7c15189c90cce029c01681b7096e038c3f9823105fe0bf432c85390bea275c21b86e90c5e184c2a68065013e154c0e686bb0132013201bc9d113aa0034007836705462724053857904c2011c4eb4021938e273c00782a31392199c05386ed12fa02ec2358021014e15e40e889d68043274c4b089d7003a246431781d1113e09c43dd84eb10320a7c06e82ff090a02a2007c0a713b21bb41a485dd12be275a006c00f13b2273c1b3800d054e27544e889c9014e275c01089c713ae27544e486670166273c4e8800d001e276406189d7139a0d9c15389d51392098404a40218af220641908301000d003e4ea80a713a20d244e78367001a0a9c4e689c71392275c44f895f0c461714073800f017600844e681b712be227c4e3862f1232029c4e88349054e272433389a30fbe219443b886b0ac21f5c06887ab124a02c401b83dd047e274c1dd847a806f032449684ff0d521ab429040218af20c84003400f801a0a9c4e889cf06ce275c4af89c7113e188c4ea89c90cce029c00780c506420d3c15489c70c5e24644e480410041003e4af889f138e24644ea80a713a20d2400689c90cce170448088fb001e1be4043400d801a00dc4ea89cf13a20d9c4e480a713ae01bc01b89c713ae27544e48667016501be198853f0602001a025c893014100de4e789d105220d9c4e6800d006e27544e480a704c215e44eb8094801b012c6c489d113b200dc6f689c717ba05741758bf1085227241ed89cf19ee0d9c1e48291066206145b680cb034e11fc0b0829b138e2f740ae82eb17e210a44e483db0196069c6ae89d50cce275c6ec85f9123231b40528d0b052e163c2f0813900ee1b84394881109ea05240c882f702e6003444e404b93aa27644e489c70cce00dc06289d6806f27344e880370186275402581ab0c1e275a025c9d113aa273403780e8806f003c016c39f096e06dc05382a306ba114c0c789c9138e199c4e780bb079e192c23b82ff05fa19644eb853907ce004c48c862f063e109402583ff0b6e0b3c34d401d93ae18bc25a4013843e086a007c9d913a20a8c4e689d5138e029c4e78367079e00dc0b0801d002606cc007802d05960af201bc9c913b227444ea80a7069202244eb4013814e273c1e7836713b20a8c4e489c70cce004c0b0801d0cb20a6c29c89d7006e17e448c862f113e0b1405a854d09d617b41ff40c3939a06dc4e889c713aa272433380bb071202cc4eb40bb938e02ec4e78367073e06dc151818f014e0bcc0698161088a0d5c2dc851705ca0ddc24d831f0e2902ee4e98961139e0e7c25b81b70546272433380a713ae039448c862f113e0b9c25a84eb0bfa09c405d829f0a72052c0a68659047a030a074c9d513a627644d18893014316640c0406f8546273c1b389c713b2058414d801d014e0d244e4866713ae17e448c862f12be18c444f80e50e5a13ac2fe80b5017601bc29c82c502960282037c9c70c5e02ec1ff853900de1ef205ac9d7113e24644e783671392199c0538427084202d410840e5939e0d9c4e48667014e275c48c862f096a09c41dc8611084614e42124037938e05844eb80370579038e0db824c81c31f9c4b888ed013f274c11a88670472027c2b486368117022c4ec40938b1e0152020c9c901260102045c6f5134a1444277808a815725f4376857b01550366317876f03e101be037865881a7029c4e487af0af102ce4e987e712e2271c317877d016501de2c0807681a31dfc21f40c98b76061a056c7170159030e03680c2817703742a6812b0bda02ea057c9d712be227c4d186670b8a2464311855b0d6613ac3a887dd124a09643d5873b08121f0408483990ad9023e05e80ae80ab1784047807700a903164d1869081871ef405dc58907fe041c13a40b593ae17241c786648127271c3be85bf04bd00c64e9896104ca23dc2b488470b6600c41738947012502ce4e988830706208a019c2f9006a08841b780330b9901c601a836f027a0a6c15f82b7023e14c40b68165020e049a031c03504420dbc0d1803380e2051c08080c0802f199c48c800d0efa167c031809d002e18fc019885d01c6172c2e986c70d8604842a280d280ff01fc0c440a5988627345f889c717ba029406582ec813308fc0db89d312e21f9c4e4809d0132033c33386330776089c22386c70d86168c3dd824712f204d2013c099004e067a057c08f117a1b9402a40ab80c2017402c879b01e902a632c8538814b01145f889c9138e2f741ed80cb1159028e4be80f68143053436d40878dfa)) (q (ReplayFast.packedGroup 6 0xac077400785e6274c4ea83d513ae1ba44e78291060208d402986bb0b4e14dc01583fa800b001c11089cf06ce002c00982f313a6029c01a89d100320a4400289d505fa0bfc1f185cd060200844e489d700560d3c014820513ae029c003822113a2002c00c802100260c0417982ff13aa357417e85cd07c6274c00289cf06ce00d40088027139202e40158d8905220d3c014858d052a33dc5b683c51a8e01145f88429188637641e48ded1a16132c26d86e109e2055c0c883a502e620443948555017a1f842038c2b0a7900a615484b7139200a402d85350b2500a64e7829113a608d428682710f760af409082cb05920b1409580df00520802015c04f13a5009e4e485010031004e4e880a7002614fc1b389ce8027006400989cd06262722009c01313a61fcc4ea89d70026274c0058019135200844e489d1000e029c4e783670522026c05c83570a0200dc09b802b0596012c15f886508cd004e0098019014e2744005857913920c4c4e64013814e2744005857900320d8c4e489d7096e06dc1a386f7031e27540108679000e273c01980b90026009c3ef87dd0fb60b32013c0070016273c12b803513a2029c4e480190af226a41578347067a1d6c34985310a02179a010c0190f2a272200cc021001627440238541038206fc00c89cd13ae00c44ea80070442029c4e489cf06ce15ac016830105fa08f42e68027024600ac109853b00921c5c1fe814310d2036a024c34f0552171a010c01913ae00844ea404780322734018800b000e08840538647010200b400c89d700422752016c9d713aa274405389c9139e0d9c04d853f009a1c5c05b86ba803300c401689d50016001c11080a7036e24e434581410c8e08540408243008e029c4e4800b000e275400c89d0808f029c00589cf048a00de05389cf06ce27441488007006a15ac1a889c9001606dc28c89d712e2038c19f850500da00dc020c9cf025a080415f82b904e21d6c29640378ac21f9c4b88037009621dc4328097047100de3f38971133e219c43c8999013e03ec2218535108a03242904031800e274400589d50062274c4eb8021939a029c4e8800b0af20bcc00389c9139e00d4148807b01220134154857b01720be403181c1033217340158049059600843ad8692806327244e980a7003100b64ea80370062017401689cc8063275400589d1000e27244e98031008100de053800b000e088402389d500b227544e4800713a2002c01889d3014e08840db8215048624e41a48047139e0a4440c856b006e275a02cc9cd008201644e7405d9392001c4e8800b006206dc4b0812d014e0d241108047139e0d9c01a8291007a080403681a310be151c14f405993a2029c4e48367013614fc38b811a808327544e680a713a2002c4e9857903a2275a01bc9a313a6258401b89a30df21bf42a740378aba012c43b88650fb2110a018c0a7003315e411082d5127206dc01989ce801727644e48501006e001c05389c9001627644ea80ab139a088416a81330d16050463689d11aba2fc44e78cf700620f240c28b6d00ca01146c489510852274c6a388f908fe342c3f080bd078a275c6ec858d1bda006201bc9d51392002c4ec80ab139a00dc4e983c518da27446ae8bf1139e33dc1e4818500b236241988b6d008a10a447c80371a8e029c00381410016275c6ec858d1a16132c02040599346012a01ec2bf0572275c138875b0c5a0c2a01bc007014e088416a81330d1608a4030400b8016276428089c8806327644e889cf06621f7c4d187dd0f560f0c4eb400b80b2276467b89cf030a31b44e8800700ba27541b3806506622db40228bf1014e1a2c3cc813312a2274c391842911f211fc1e28d4713920504153834f055214fc6c483c9069235744eb8dd91bda00c4636842911f2310c3458799014e05044e783c9006a0d9c67b800b036630ac01e853d11e20af40a9891517be342c3ea80cb006d00c60188019017a342c3f04059939a016201bc4e1006d01964ec87df13461f743d583c313ad00de26d85550e5207e400c881103161abc2d0803680bb01dc4ec805d00ca01bc3bc817d13ad01964eb8cf713b2273c0c28c6d000e1e64099868b00ca275411489d30e462fc44e8806b06622db4022842911f211fc1b38291014e0d3c1548d89078a351c6ae8779028201741e480310082376203bc9cd00b3276405389d1139e0d9c02c877913ae275444f80a280b32764376805913ad01be4ec86f5139219e44e889cf06ce029c166853e8083342c6f687e1008100c64ec889f139e274c2b589d1052227246fe8dff006223740958121012e14d42e1859504de0c6406d8831102901ae003879902661a2c032822913aa27644d1804b13a5019605389d1139e0d9c4ec853f13aa268c030804b13a501864ec89c913a2273c04d80a706ce275400483490a7e268c00387990cfa05044eb889f00b202344838561035601a448b82630b9e068c03585aa80bb27243ca824313a2273c003836713b2029c4e481410f321a2c295867d035606cc4eb889f12be01643bc82f1007a15fc28489d513a601a44bb89970ad60a1c49181eb1082253202cc53f0c1e2752023c4850109010605e8018806f05242c78191117a0bdc6b387d10311006626d8018805b02ac4e44017938e2724030805d00b2199c0b889d6801f0a242a740079392) (q (ReplayFast.packedGroup 6 0x13644ec89cf030a2724005867918da2fc44e6867d002608844eb889f09c614240d58219047e2db4022842911f211fc3338bdf0196001c01c848b1bb229fc4e883c91bda13744ea8d5d001225dc68587e10006044408b891308da03ac16d85a100ca163c6c480548017001427184d909ba001c4ec89d7113e342c28481ab12c2273407c848b0016273c4e88291002600d4110836709a613444ea800d13aa342c00284d913b2275c44f84e30a1206ac0038961139a03e424589cf13a20a44009803504420d9c26984d1014e2724230892300060dfc11f803f001e273408380250c2e031c0ed81e105ad003e1d48079019a075c01180c0801b12ac48682b91226005c00181d300f208fc29881e503ad000e00284d913b2275c44f84e313aa02344e48009000e0f146ae89cf13a20f240c284cb02fa31b428481ab12c2273407c848b1bb22f7c1288291002600d4110836719ee134c26884dd014e2fc45b68045019610a447c87e1025e000c3ad89170572005c2e7800f1b121b840084003939e27441e4800509b227640c284cb1aba001c4ea83c519ee275c0be8c6d17e22db4022842911f21f84097889f09c602344e480090a1206ac2458dd90522004c01a822112c20d9c6f684d309a21374053833d00ca3624370800d002a1d2400d85cf00220afc01e8271051e1f542c785e10aaa1ca4017889d0006119c28681050b8607ac3ec4017939a0804083803b03f6017a008c12b078a27341e48ded13b20b8c1748011035e03ac4478684802316842c785e10aaa1ca401780d506d6030411981dd003e075a006cdd9139e0f2400284d913b206142658d5d13aa0f1467b89d702fa31b45f8842911f21f840978367113e137427189c9067a01946c486e10a120a4400682710eaa16b4389828f0faa163c2f085550e5200bc13e8264801b33dc3f08d5d13aa273c1e4829b057e23dc17081770b42024a005c007000a136468589c90116001426c89d9000e258426e84e313ae376400e86b90d2e003413887b90f56362403a89cd000a138c00384d90d7206ac0098221139e274414888f102a6086411f824306ce0afc1708ded139227546ae83c500160ac46a3801080272754003800509b227644e480090fd6271c333896109ba138c4eb8017003a194c44f86c90d2e2464317808d0f761ee43d5892300fa019c36285a30cda08d42b485710efe057c0648454800f27544e78007006a08846a489d3000a13644ec818506ce33dc6f684d309a2137427180a717e227240058bdf02ba274414883c9027a275c6ec85f9078631b40d586ed139a006421488f9004211fc33e8219048608fc5b680cb0026001426c89d909c6001c4e989d113ae0f0c4e48cf7139e06142fc8c6d0dda2fc40538367044200d40058bdf02ba0a4409e8019085223e423f895f09ba342c01340138026161400182b10b4211f42cc8d89011e342c2c7401397e2274c003800b17be001426c89d909c627444eb83c30dda27340d585f904422724010867d043208fc5b680cb048619ec67b89cf030a31b40538367006a0574148813d003210a447c847f1bb20f246a484dd05f6004c00284d913b2138c4eb83c30dfa1be444f8065041204842cc86de802736246ae80510dc2342c13d80128043001426c800713a627444eb85f918da276427183c30dda2fc405389cf06ce088401a800b17be0574148813d003210a447c895f1bb20f246a4818519ee37b426984d109ba272468584cb0fc2009c010805b053a00a44e48535000a13644ec89d7113e273c1488009006a137427188930ffa01942b0808d067a1d6c48b86930b9e0ba42cc887b0086175c220865480533624001808f0b1e0a3c3ea400380060d9c47b802906ee0b8c06b820c8053000c02b88f701aa0b72013cd49139e0f2467b842911f21f8405e89d913a6275c44f8dd9052200d41b38ded08961634020832f0672160c6ae8b6d0aaa032c0e785a1055600ba010cd49139e001c4e883c919ee001426c89d909c6274c4eb83c309ba342c2fc8c6d0dda2fc40538367044200d40058bdf02ba0a4409e8019085223e43f080bd030a132c6ec82fb0042001426c89d909c6275c1e186fd0df2227c4e789c900120d9c26e88930ffa12640328561011a0cf4034891704e216642e7887b008617542eb825d06461174104882d1066105409040218b0636243708d5d0aaa1ca4009401997e201140b58b6d067205da009cd0b13b21bb462189d71bb2273c1e4815d1a9233dc6f6802f1022062c44e86af02d600fc0a48b6d0342032c17b88ad09da01fa008c9cf0792001426c81850996136c3708c43139a31b4148836719ee13742718bf10536078c44e802f0e52155405e87e111f207fc61581948017273c01a822106ce001426c89d909a6134426e84e3014e2724333816113a20a4444689d702a617e44af8697078600740d586ed01ce08644e687ab048608cc038823f0a6e01d403983df0a41001e00284d913b2273c4e381611392199c1b384dd09c6029c4eb895f113e24643178697003a243431183d30862039c49189d10e76005c14d87c109f60e541cb87e50326001c362807d0fc60314057400793b204842f688e1021e042418b877907560aa412d89d4800b27444e7800b06ce004c17989d3014e15ac4ea89c90032001415a89cd0042001c29a89cf0522) (ReplayFast.packedGroup 0 0x272c000800509b22764003800900061c8c4ea40098fd62752001ccf7000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8400000500000000000a000000000000090084000000810400000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8400000500000000000a000000000000090084000000810400000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8400000500000000000a000000000000090084000000810400000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [46, 52, 59, 86, 91, 100, 103, 157, 159, 204, 206, 230, 235] 0x8400000500000000000a000000000000090084000000810400000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 23 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j10.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
