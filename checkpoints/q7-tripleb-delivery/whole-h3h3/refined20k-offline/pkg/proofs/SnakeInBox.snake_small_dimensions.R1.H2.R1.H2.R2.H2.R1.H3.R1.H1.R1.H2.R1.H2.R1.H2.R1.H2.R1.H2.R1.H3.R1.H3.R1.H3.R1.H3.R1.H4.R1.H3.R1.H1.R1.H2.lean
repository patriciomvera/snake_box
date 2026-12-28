import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21b435865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x87)) (.fork (leaf 0x1c62cc51883) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15e27c4788b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xba56d236)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1ea1d432855) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1b23542c855)) (.fork (leaf 0x1622bc568a9) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1762744d81b) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xd95ab248)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1be35c63897)) (.fork (leaf 0x1e61ec3b873) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xbe15c0f817)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1da3946686d)) (.fork (leaf 0x13e2644b893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xca58d240)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x116a2b)) (.fork (leaf 0x13224444809) (leaf 0x115623444))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ba354668c5)) (leaf 0x1722d459835))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13e25c4781f) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe3dc037e)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 2 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 11 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 7 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 14 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xde1ac3384f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13c848))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc357f23c)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa3746d89d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x110619430))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1ee35c5b897)) (leaf 0x1101b1))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17a2844e81d) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xdf5b724c)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1318b2))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x720dc1a833)) (.fork (leaf 0x1da2c45682d) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1b22644b889) (leaf 0x1408d0))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xd1d9c336)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1da394718a5)) (.fork (leaf 0x19a2744688b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xb255d2b8)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x2023fc7e881)) (.fork (leaf 0x14227c4c821) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xe95cb252)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(bitC h 23 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 9 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 16 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ea35469855)) (.fork (leaf 0xfa1b43582d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2102202402803004)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ce38c53867)) (.fork (leaf 0x1a224447889) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xbf57723a)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1c23746d8cd)) (.fork (leaf 0xee1cc33837) (leaf 0x10de14266))) (.fork (.fork (leaf 0xda14426845) (leaf 0x17a2b44e88d)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd619431843) (leaf 0xdc5b1360)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e61ec39833) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x7a0d416825)) (.fork (leaf 0x1762bc5582b) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xce595242)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ce394718a3)) (.fork (leaf 0x15623445883) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1be36c6b8d3)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x110a1f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xe6dc6250)) (leaf 0x19a32c6284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 12 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 15 5 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1be3646b857)) (.fork (leaf 0x1021c434831) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x13a2340e80d)) (.fork (leaf 0x1622a453889) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1f23a473869)) (.fork (leaf 0x16a2744c895) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xc6d8623e)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1622bc568ab)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x12781e)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xfa1d439835) (leaf 0x1328b4))) (.fork (.fork (leaf 0xb214424809) (leaf 0xbe15c27847)) (.fork (leaf 0x1de2bc5582f) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13e2744d893) (leaf 0x141852))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xd5da4246)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da39462865)) (.fork (leaf 0x3183305609c11a2284200c) (leaf 0x139842))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xb6565234)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x2023e470881)) (.fork (leaf 0x1822844e891) (leaf 0x14b866))) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0xed5d3254)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 6 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(low h 70 [69, 66, 78, 86, 102, 6] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 1 6 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(inc h 17 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e635c698c3)) (.fork (leaf 0xda1ac3284d) (leaf 0x12c828))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x6a054)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1d239c638a7)) (.fork (leaf 0x11718f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xbd5732e4)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf21dc39837) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x2023c440871)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xdb5af24a)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ae31c4b857)) (.fork (leaf 0xf61cc31833) (leaf 0x130830))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762b4558a3) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1161ed)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x121812)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x2023846c8a1)) (.fork (leaf 0x19226444809) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ba36c668cb)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1288a0)) (leaf 0x10f1cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 12 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 15 1 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1de1bc3584f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x10210418821) (leaf 0x15222414809)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1d239c728c9)) (.fork (leaf 0x16a2744a893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xc4d82302)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba3544e85d)) (.fork (leaf 0x104a07) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1da394568a5)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xe05b924c)) (leaf 0x38c358670c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b235464859)) (.fork (leaf 0xf21d439855) (leaf 0x106605262))) (.fork (.fork (leaf 0xb212423809) (leaf 0x20230440841)) (.fork (leaf 0x1622bc558a7) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f63cc59873)) (.fork (leaf 0x1722844c889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x123896)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x19a2b44888d) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xb4561234)) (leaf 0x1ee2e45b8b3))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023f47c881)) (.fork (leaf 0x1c22844f821) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0xeb5cf252)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 5 7 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 13 6 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 1 2 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 16 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b23544a855)) (.fork (leaf 0xda1942682d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1111a5) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1a22c448889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc157b2f4)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021e43a859) (leaf 0x134838))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1ba3544e895)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1422744a88d) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe619431823) (leaf 0xdd5b3364)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c23646b859)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xda1ac1682b)) (.fork (leaf 0x1622b45282d) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023c4688b1)) (.fork (leaf 0x10d197) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x122894)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e639471863)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ee3cc738e3)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1c22844f89d) (leaf 0x149862))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xe7dc8250)) (leaf 0x1da3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 15 7 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ee3646b857)) (.fork (leaf 0x1e61ec3a873) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xca12422843) (leaf 0xba1540e815)) (.fork (leaf 0x1722a452889) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1aa2744a815) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xc8589310)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x18622c41803) (leaf 0x114621440))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x17a2ec5a8b3)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x2023e47b8e9)) (.fork (leaf 0x14227c4781f) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe2dbe37a)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xea1cc2a835) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b62744d893) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x124898)) (leaf 0x2023045f8bd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x11518d) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb8569236)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x20238460881)) (.fork (leaf 0x1c22844e821) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xeedd63aa)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(prev h 6 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 14 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 2 3 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 17 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b635c69893)) (.fork (leaf 0xe21b43582d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x4f01e)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1de3a473867)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x125643274))) (.fork (.fork (leaf 0xb215422815) (leaf 0xbc5712e0)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf21dc39867) (leaf 0x133836))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xde1ac33863)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b627c4d893) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x12581a)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1e61dc39863) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xca15424845) (leaf 0xee15c1b817)) (.fork (leaf 0x1762bc568ab) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x1ae2644b893) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xcb58f240)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x2023846f8d9)) (.fork (leaf 0x19224444809) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1ea3946a8c5)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1be27c4781f) (leaf 0x14785e))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe45c1380)) (leaf 0x3943a8670cc1963084504a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 3 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 14 7 (by decide))⟩,(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x12222408809)) (.fork (leaf 0x16e2bc538a3) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16a2644a893) (leaf 0x12be50278))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xc3d802fe)) (leaf 0x10e1b9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c23746689d)) (.fork (leaf 0xfe1ec3986b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1be36c4f89b)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17a2744a81d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xdfdb824c)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c23646a859)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x105e04262))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xee1cc1b833)) (.fork (leaf 0x1da2f45682d) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1722644a889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xd2d9e33a)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ea39471865)) (.fork (leaf 0x15a2744888d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xb355f2bc)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x2023fc70881)) (.fork (leaf 0x1c22844f891) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0xea5cd252)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 5 5 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 13 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 16 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ea3646a895)) (.fork (leaf 0x1da1b43584d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x2402803004003004)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee39c63867)) (.fork (leaf 0x16224446889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xc05792f0)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10e615266))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x17e2bc4f88f)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1422744d895) (leaf 0x145683504))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xdcdb2362)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61cc31853) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x15a29416825)) (.fork (leaf 0x15a2ac4682d) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2023c4778b1)) (.fork (leaf 0x16e27c4b817) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xcf597242)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e6394718c3)) (.fork (leaf 0x19623c45883) (leaf 0x13783e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1d239c728e3)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2023f47a8bd)) (.fork (leaf 0x14227c4e891) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xe75c7250)) (leaf 0x1da3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 15 6 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b235c63857)) (.fork (leaf 0xf61dc3a873) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1d22a453889) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d239c54869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xc758730c)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x12622c41803) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xde14427847) (leaf 0x17e2ec578ab)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee39c5b877)) (.fork (leaf 0x14227c4d897) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xe25bd24e)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f63746d8cb)) (.fork (leaf 0xea1cc32835) (leaf 0x10960b264))) (.fork (.fork (leaf 0xd216424809) (leaf 0xa213c2684b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13de74282))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xd65a5348)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x10e18d) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe615429813) (leaf 0x11b806)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x2023c470881)) (.fork (leaf 0x14227448821) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xee5d5254)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 6 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 14 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 17 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e636c698c3)) (.fork (leaf 0x1da1b435865) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x7506a)) (.fork (leaf 0x1ca29451825) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x14224447889) (leaf 0x126645274))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x11d80a)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1dc39837) (leaf 0x10d613266))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x2023f44087d)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xdbdb035e)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf61cc29833) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1422741081d)) (.fork (leaf 0x1762bc558a3) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1e23bc738af)) (.fork (leaf 0x16e27c4b893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xcd593242)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e639c728e3)) (.fork (leaf 0x11e23445883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ba36c6a8d3)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f636c5d87b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xe65c5250)) (leaf 0x1da344668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 12 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 15 4 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021c437851) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16e2bc53827) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d239c72869)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12de54278))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x11f88e)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1de39c578a7)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xe0dba24c)) (leaf 0x1131c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f23646a859)) (.fork (leaf 0xfa1d439865) (leaf 0x107607262))) (.fork (.fork (leaf 0xb212422809) (leaf 0xda19426845)) (.fork (leaf 0x17e2c4578a7) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1e638c59873)) (.fork (leaf 0x1b22e44c889) (leaf 0x13be70280))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xd4da2246)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1d2394628a5)) (.fork (leaf 0x19a2744680d) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xb5563234)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2023f460881)) (.fork (leaf 0x1c22844e899) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0x12a8a4)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 13 7 (by decide))⟩,(bitC h 34 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 1 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1da1b42682d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16625449883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11e88c)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021e434839) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x17e2dc4f897)) (leaf 0x3603c0600b11582a048030))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ba2844e88d) (leaf 0x146685508))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x12689c)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f23646b899)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1622b41882d)) (.fork (leaf 0x17a2c45682d) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee3d479873)) (.fork (leaf 0x1422644b889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xd159b244)) (leaf 0x3783f0600bd1682b04e03c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1e639c718a3)) (.fork (leaf 0x19a2444688b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc214427811) (leaf 0xb155b2b4)) (leaf 0x1ea2f45a895))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1822844f899) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xde1b435863) (leaf 0x129822)) (leaf 0x1da3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 9 4 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ae34c63857)) (.fork (leaf 0xf61dc39853) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xca13422843) (leaf 0xea1541a815)) (.fork (leaf 0x1d22c454889) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x120890)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1101df)) (.fork (leaf 0x18624c41803) (leaf 0x114e22442))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x17e2ec5b8b3)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x2023e47a8d9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe35bf37c)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1be36c6589b)) (.fork (leaf 0xfa1d42a835) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xea1cc2a853)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b62744d88b) (leaf 0x142854))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xd85a9248)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x15e2444788b) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xb956b236)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x85)) (.fork (leaf 0x15629451883) (leaf 0x14c868))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x12b8a6)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 14 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 11 4 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 2 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe21b43584d) (leaf 0xf15db256))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x4e01c)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1de3a4738c7)) (.fork (leaf 0x15e27c4780f) (leaf 0x124e42274))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xbbd702de)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1ea1d432835) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x20238440861)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17627c4d893) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xd9dac248)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1be35c63857)) (.fork (leaf 0xee1cc31833) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x13e25c0f817)) (.fork (leaf 0x15e2b4558a3) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1da3945686d)) (.fork (leaf 0x16e2644b893) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xcad8e240)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1181df)) (.fork (leaf 0x15224444809) (leaf 0x13683c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1da394668c5)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1be27c4b81f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xe45c124e)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 3 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 11 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 14 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xde1ac3382f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x13a2644a893) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xc357f2fc)) (leaf 0x3703e0600b91682a04c038)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c23746a89d)) (.fork (leaf 0xfa1ec3986b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x17a2ec4e89b)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xdf5b736c)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c23646a899)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x105603262))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xea1cc1a833)) (.fork (leaf 0x17a2b45282d) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1422644a889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xd259d338)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea394718a5)) (.fork (leaf 0x19a2b44688b) (leaf 0x138840))) (.fork (.fork (leaf 0xc214426849) (leaf 0xb2d5e2ba)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x2023fc78881)) (.fork (leaf 0x1822844f891) (leaf 0x14a864))) (.fork (.fork (leaf 0xf61b43582b) (leaf 0xe9dcc252)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 5 4 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 13 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(inc h 16 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b235462895)) (.fork (leaf 0xda1ac2682d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x14224446889) (leaf 0x13b846))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xbfd782ee)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1c23746d89d)) (.fork (leaf 0xee1cc2b837) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ba3344e88d)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x145683286))) (.fork (.fork (leaf 0xd619431823) (leaf 0xdcdb224a)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b235c6a899)) (.fork (leaf 0xe618c29833) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xae12423843) (leaf 0xda19416825)) (.fork (leaf 0x17a2b45582d) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x114a27)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13766727e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xced96242)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ce39471863)) (.fork (leaf 0x19623445883) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f63cc6d8d3)) (leaf 0x1722d452835))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023f47d8bd)) (.fork (leaf 0x14227c4e899) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xe6dc638a)) (leaf 0x1da3346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 4 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 12 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 15 5 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b235c63897)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xda1341680d)) (.fork (leaf 0x1722a453889) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1d239c64869)) (.fork (leaf 0x1aa2744c895) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xc758723e)) (leaf 0x1f62ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x2022043c841) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x17a2ec568ab)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x12789e)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1101d9)) (.fork (leaf 0xea1cc32855) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd214424809) (leaf 0xde19c27847)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17627c4e89b) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xd5da4346)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ea39452865)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe615429843) (leaf 0xb6d66234)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x2023e460881)) (.fork (leaf 0x1c22844e891) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xeddd4254)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 6 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 1 7 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 17 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e635c69893)) (.fork (leaf 0xda1ac3282d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x72064)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1d239c63867)) (.fork (leaf 0x12223c46889) (leaf 0x125e44486))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xbdd742e6)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfe1dc39857) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x2023e440879)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xdbdb024a)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61ec39863) (leaf 0x1308b0))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762b45588b) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1181ed)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x121892)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1922a444809) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1b235c6a8d3)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xe5dc4250)) (leaf 0x1181cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 12 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 15 3 (by decide))⟩,(bitC h 36 1 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1021c437869) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x19222424809)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1d239c728a9)) (.fork (leaf 0x1aa2744a893) (leaf 0x12d653278))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x11f80e)) (leaf 0x17a2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021f43d85d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3945a8a5)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xe05b9370)) (leaf 0x1101c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1f23646a899)) (.fork (leaf 0xf21d439835) (leaf 0x106e06262))) (.fork (.fork (leaf 0xa212422809) (leaf 0xba15426845)) (.fork (leaf 0x1de2c4578ab) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e638c69873)) (.fork (leaf 0x1b22844c889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xd45a1246)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ea3a472865)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xae15429843) (leaf 0xb4d62234)) (leaf 0x1722dc59837))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x2023f470881)) (.fork (leaf 0x1822844e899) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0x12a824)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 13 6 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 1 3 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ea3544a855)) (.fork (leaf 0xfa1b42682d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1171a5) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x340580a012223846010) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11e80c)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021e434859) (leaf 0x1348b8))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1ea3545a895)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1422744a81d) (leaf 0x146685286))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x12681c)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f23646b8c9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x103e00260))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xde1ac1782b)) (.fork (leaf 0x1da2f4588ad) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13225c4a889) (leaf 0x13866927e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xd0d9a244)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e639c718c3)) (.fork (leaf 0x13a2444688b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xb0d5a2b2)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x2023fc7b8df)) (.fork (leaf 0x14227c4e821) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xe7dc838e)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 0 2 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 15 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b235c4b857)) (.fork (leaf 0xea1cc31853) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x13a2540e815)) (.fork (leaf 0x1722c454889) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x120810)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x14624c41803) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ea3cc5a8b3)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1be2844f81f) (leaf 0x14685c))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xe35bf24e)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1ea1d439835) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb215c2a853)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1762744d88b) (leaf 0x13f677282))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xd7da8248)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x11718d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xb8d6a236)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x5)) (.fork (leaf 0x14e29451883) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x12b826)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 14 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 11 3 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 2 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b635c69853)) (.fork (leaf 0xfa1b435865) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x6704e)) (.fork (leaf 0x16a2b4528a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x11318f) (leaf 0x125643484))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xbcd722e2)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf21dc39857) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xf61cc35863)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3cc72875)) (.fork (leaf 0x17627c4d88b) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x12589a)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1be35c4b857)) (.fork (leaf 0xf61cc31853) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xca15426845) (leaf 0x4207c0e81b)) (.fork (leaf 0x15e2b45588b) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1121ed)) (.fork (leaf 0x16e27c4c897) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xcbd9031e)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x2023846f8a1)) (.fork (leaf 0x15226444809) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ee39c6b8c7)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1478de))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x128820)) (leaf 0x10d1cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 7 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 15 0 (by decide))⟩,(bitC h 36 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xde1ac2782f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1322240c809)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1aa2644a893) (leaf 0x12c651278))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xc4581300)) (leaf 0x1101b9)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba3546689d)) (.fork (leaf 0x1f61ec3986b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1f636c5d89b)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x17a2744681d) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xdfdb836e)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf21d439865) (leaf 0x105e04406))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1722dc1c837)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1b22644a889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x123816)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ca38c628a5)) (.fork (leaf 0x19a2744888d) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc214426811) (leaf 0x11a804)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023fc60881)) (.fork (leaf 0x14227c48821) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xeadce252)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 5 6 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 13 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 16 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ea3646a855)) (.fork (leaf 0xe21b43282d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x640a813024043084)) (.fork (leaf 0x10f1a5) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16228448889) (leaf 0x128649276))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc0d7a2f2)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021e43b869) (leaf 0x10e615428))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x17a2d44e895)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17a2744d81d) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe619431843) (leaf 0xdd5b324a)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c23646b899)) (.fork (leaf 0x1e61cc31833) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xea1941a825)) (.fork (leaf 0x17a2c4568a5) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2023c4768b1)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x122814)) (leaf 0x17a2ec4e83d)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e6394718a3)) (.fork (leaf 0x1962ac45883) (leaf 0x1378be))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1ea3cc728e3)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2023f4768bd)) (.fork (leaf 0x1822844f89d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xe75c738c)) (leaf 0x19a32c4684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 15 6 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ee3646b897)) (.fork (leaf 0xf61d439853) (leaf 0x12f82e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x7a0d40e815)) (.fork (leaf 0x1622a452889) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xc7d8830e)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x14622c41803) (leaf 0x11462126a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1722dc5a8b3)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x112a23)) (.fork (leaf 0x1be2844f88f) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe2dbe24e)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1ea1d439865) (leaf 0x10960b414))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1762744d893) (leaf 0x13e675282))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x124818)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x10f18d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xb7d68236)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x2023c460881)) (.fork (leaf 0x1822844e821) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xee5d53a8)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 6 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 14 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 11 0 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 2 2 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 17 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e636c69893)) (.fork (leaf 0xfa1b43584d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x79072)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1de39c71867)) (.fork (leaf 0x16224447889) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x11d88a)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c23746d8d5)) (.fork (leaf 0xee1cc33857) (leaf 0x10d613424))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023fc4087f)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1438d6))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xdc5b124a)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61ec39853) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x103145) (leaf 0x14227c1081f)) (.fork (leaf 0x1762bc5588b) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xcdd94242)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ce394718c3)) (.fork (leaf 0x13623445883) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ea3cc6a8d3)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x10ea1b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x148860))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xe65c5388)) (leaf 0x1a23346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 12 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 15 4 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be3646b897)) (.fork (leaf 0x1021c437831) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xba1340e80d)) (.fork (leaf 0x15229c52889) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e23a473869)) (.fork (leaf 0x1aa25449815) (leaf 0x13d84a))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xc658523e)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13583a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee39c5b8a7)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14585a))) (.fork (.fork (leaf 0xd219422825) (leaf 0xe0dba372)) (leaf 0x1181c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1d439855) (leaf 0x10760740c))) (.fork (.fork (leaf 0xd212422809) (leaf 0xea1942a845)) (.fork (leaf 0x1de2c45788f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e634c59873)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13be704de))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xd55a3246)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ea3b472865)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xae15429813) (leaf 0xb5d64234)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x2023e478881)) (.fork (leaf 0x1422744c821) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0xecdd2254)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 6 3 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 13 7 (by decide))⟩,(bitC h 34 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 1 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 17 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21bc3584f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x12620c09803)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13625c49883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc2d7e23c)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021e42c839) (leaf 0x110619268))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1be35c4f897)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1422744681d) (leaf 0x144858))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xdedb624c)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f23646b859)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x131832))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1622bc1882f)) (.fork (leaf 0x1622b44682d) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f63d479873)) (.fork (leaf 0x1722644b889) (leaf 0x140850))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xd1d9c244)) (leaf 0x1171bd)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1da394718c5)) (.fork (leaf 0x15a2744688b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe214427811) (leaf 0xb1d5c2b6)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c22844f899) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x1298a2)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 9 5 (by decide))⟩,(bitC h 29 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 0 4 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ee35c69857)) (.fork (leaf 0xf61dc39833) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d22e454889) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1da394668ad)) (.fork (leaf 0x10f195) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc9d8c240)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1141df)) (.fork (leaf 0x18628c41803) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f63cc5d8b3)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x2023e4748d9)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe3dc024e)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1f636c698cb)) (.fork (leaf 0xea1942a835) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd613425843) (leaf 0xee1cc2b853)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xd8daa248)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15e27c4888f) (leaf 0x13a844))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xb9d6c236)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x7)) (.fork (leaf 0x16629451883) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf05d9256)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 7 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 14 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 11 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 2 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 18 3 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb3416983d28a3b39c474044b3896633f228cc4b319f5145e2598cf88a2b12cc67b4513896633d2218c431182914462188c128a1f10c4608450d8862303a285c431181910f621e8c068a1310f46024507887a300a282c43d180113e621e8bfe88cf119c5f444f388ce2f9a278c46717c913be2338be289d3119c5f044df80162f6226dc49f1701135e24f8b7e89ab127c5be44d3893e2dea268c46d16bd125e24b8b4e899f125c5a6449989322d02255c499167d111e59884ab088e2c8a266c4ab163d132e50087a8899327f430a44c793fa13ca262c9fd09e1092e12587a11415130e21484c18c4219ea25fca070842098415f44bd8bc6179450d44bb94161e6c49488fa89731e6c49487be896f0f6c29687f90a4103d607a8a04896b344c68a826384c6281a259ccf1000233ca254c7070e121c2c38683d50fce1fa450d449b80ea01b224ac2a700b20aba242cb5716b2020a233cbdd07c62f7a21ecbfb0c5a2ff221dcbeb14aa2fb2218cc090802302a217cbc9178e2e6c5268b9c81c72ec406f8bb28017002c5e18bb117660784005849d093e2f0c0718b7117022e4c005849f08da2f0c0718bc517522eac5cd8b9d171e2dfc2598b6e83c32e145258b8681c72ecc5d88b6714862da2005c4b501c6127c5c1849d16ea126c5b2849716aa0784218843b087a119c217800b1cfe39f4572400b80162bca217c42f1601119e2428b0a887b119c58c443b887a2ca2218c4311671078624a8b4681c7127c24e846d092e12645cb8b99170a2e1c5c08b7116e62d9c5b48b61169e2d04071844708762c845918b1d1622078458740e396622cac59680e3095112d624f849d08da2eb45d78b9b173a12bc5c98b8116e612ce5af8b5714762d62257cb9d17362e145248b86895712ac58683d7161d12ae21d8b10895316f4502449f96ee0fbc5bc449d88da126c5b1446d893a127c236844708762ccc59a8b2d16422c8c58e8b1103be2c3a24fc4991685127624b8b508937126c24c84951689126e24b8b5289332cec0018b3c892f2d241ed8b4a892b10c42368b36886310f42188b26887b119c21e8b1688cf12142338b08890b121424a8e7d1cf62b8a24ac00b15e112162178afe88db10c42238b24886310f42188b14887b119c21e8b0688cf119c2368e7b1cf22b82236c00b15dd119e2178afc888f10c421d8b12886310f42188b04887b10f42238e791cee2b7a223c00b15d910f62178afa887710c4581843b087a39d47398ada887b002c574443b885e2bda218c431087639dc73a8adc8877002c575443195f210be4ff8af4801727ec573400980122a3c005442d80122a34005442b80122a2c005442380122a24005440780122a0c0054007801229a40054005800a28ac0034401800a28a400343ef800a289c0034003800a289400340018002288c00143e38002288400143db8002287c00143d78002287400143d5940227f450b43d393fe27ec50a43cf93fa280450943c993f627fc50843c3801627e400443bb801627d400443b3801627c400443b1801627bc00443ab801627b400443a9801627ac00443a3801627a4004439f8016279c004438b8016279400443878016278c004438580162784004438393ae002a1c0c9d300150dfe4dd800a86f72554005435d918e002a1abc7bd000d0cbe3db800686531ed400343278f62001a192c78b00050c563c4800286131e1c00142e18efe002a16dc77d00150b663bd800a85af1de400542bd8c7e001a15dc63d000d0ade31d8006856718e400342a18c6e001a14dc635000d09d6318800684e718bc00342718bfe000a137c5fd000509b62fd800284d715b400342698ad2001a133c565000d09962b1800684af1584003424f8abe001a126c55d000d08e628f800284631474001422f8a2e001a116c515000d08a62898006844f143c00342258a1a001a0fdc50b000d07de26b800283cf135400141e389a6000a0f0c4cf0005077e266800283b7001c265800483b3001c26480048393001c2638004838f001c2628004838b001c2618004835b001c26080048357000c25f80008303000c25e800082f3000c25d800082ef000c25c800082eb000c25b800082c7000c25a800082c30024259800a82bf12bc004415d893e00220adc49d0011056624b800882af10bc0044155885a00220a9c387001105461c28008829f09d4002414d84e600120a5c271000905261378004828f09b4002412b84d60012094c2690009049e1338004824b0994002410d84520022084c227001103de11280088197058c00240c982c20012062c15f0009030e0ae8004817f056c00240bb82b20012054c1570009029e0aa8004814b054c00240a382a20012050c12b0001027e0948000813b049c000409b824a000204cc0a90009021e0538004810b0294002408181460012038c0a1000901be04f800480d70274002406981360012033c0990009018e035800080c301a4000405f80c6001202ec0610009016e02f800480b30174002405780b6001202ac0590009013e02b8004805301540024027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2e840f08498903b2e140588b86902b1cdc55a873a90270a0c14283c88f17283c4d586b50f15202e501874b0a6e15ba321ca0309d6190a404c8811592221a3ffcc490d12312a1c9c3930791130634084c085d3158c174868507a90b0e50382bf0586095402e83d28f7b1ef459744d589aa2eea318c6311c891ff63188e428fd713545de4485890a2d6a3d7c7af16d51f9601c805f055104fe09f80cb03a91f7e6af82d51ac11c3e64c870f19351f666cf88551b411c5664c871519351f4e44f86d911061f0c1e7412b854e04ac15447d1850e220a3e6c697034e0f54329c00507a5183666b877119a918266538c9914ce326a2daca03019e291c06645958eda1cd227ac00105d61eb226fc58b0e6910a62148a0687f70abc51782aa87e70fec53b83f289b3282c123847f076d135e428884d14351346505824708e60eda257c42702ce0ffa24fc9cf09e912762a985c688db194c50744678c5619ca21ec1430426061221dc6090c1a084c01781848863140c162c2c5140d03ee505838f08120eda07ac3d709b1038e3fc87f5079d036e50280f5148203ea059c34d06922862005c43b0f9a10c421e849717f2119c26b84d1001611b424e849f17b22f1c5ed8b85095e036c5c38b8517922f1c5ab8b590166165450140db96be2dcc0718b87170a2f245e38b6716d2036c2da8a0481c72e045b78b7f172a2ea40718bbe89a313445c784df085e2e9226bc4df085e135c5d48bc100162f6a3e6c16d184510ee61a8c330f9a10ec61247cd892e2fd4284851109e705b4610449789e61f3426a8bc1092e135c5d547cd97ae13545dd8bb117662f545e48a4f178d135624b8ba7174a12bc24cc4471715125e22384d11721111e26a87cd0fa2125c24c87bd088d1f462428b5c8f9b1ebc5b647bd8f7a2814596850316551ef6595805316591eee671800719c91ee669080051a451ede69782871a611ed66e283791b8d107670a841d1c2d18c63188e4108f638fa318ca0b0c611ece730842d1cc5136e73480091cd5135e2688b9509b61ebc24e8b7089a3135c3d9848509a11ece3d78b6e82db305c60c816d14191ec631587690e01082e64c820b19351ebe5b3809716d117be5e38bc90bea17bc1ea45e98c561da42f44659908619623d6c25b050608ca373c5310dcd1ea63ff852b0a411e8650588fb158a23f23ccc1a914310ba633982750ced0b9617482e507a51e3e0d381828f17283c4b88acf12f111de23b878988f6282a22fc45f141d1e1e3b685c68f0b281c28f83d3008a178a094c33b02520d023c0ca0706ee1dfe02582be8efb1ce44e389c3143509ce13982a10ce911ee4c3847b141d1d4e50285c90ea61dee2ea83d48ef30abc24a8a0b077e0edc0a680c307a5100e201840f14311d9e506841302d20fd22d8c5b114051d8e51e81d483af07ac09d81d6879b282c2058391076d0f2e1e583cd07a51d7e1d383a507911d76202841114311d6e503837905910a1e5068287140d1d4e50285c9049a171a3a2c51f05511cc6239838f08c91cae47b8a0a8e4307b41e9471b80fe033a2f8c5f10be6286a2f5c92b124e249449483d50bd617b450d47179bfa24b46ff471190d221bc1ea46f991122a9c44546f583a228dc0ea440d881a2832379c28707f11bc650683fb14f20fd231fc2ed0c7d014e0298a068c5f124c317453d8a7a0fd2375c52b0b55179640785e4894f1d4425346e38d661ac436ec7c1079d1b6640687c11105181e3a886068dab1c5c3888a1a8da319ec54a86788d9b1dac35a873a8d9710841fc46078c8a15cc3b686068d930b0c50346c7989e3192362cc9903e2326a07cc0f914091b0e322873e8d8328341cd84210d3508c61188271079d1aae3ba854d0d76184a300c99f0c011a8630486028cdf1f8433744c3884e130a34dc3f314191a1e71484231c551a0e3d389168cff367c1a88da08cdf1764465445d85da11722aac2ed08bd025e04b85551409199e6bd8d8a8ccb373c2038dd08cb7392c32d466387361162330c57f13921cea32fca07084e0b0a253c4a70ae619142fb442b8856395232dc42b1ca5196640188868caf249c4928a1a86f30de45034655934a266c50d465388c6298c22c45cd8b9a172a321ca030ea215cc2d645cd952a17322b8c5710a4118fe239845c8c7b11e431dc1af08bd18e635586028c6f11e422f460f9366183a31ac57f1392221a319c31d14de0c7a318ce3f09023902317c1af08c910ae727842b1ca1188e31589168c331dd430946178d7e1af41e746158b3625c2309c9ab0c1f18ac37d46078e722afc39f4601934e286a2ffc5790b5517f631283ce856709a415983d48bf7280c3a885bc8bf3203c35d85790a4117de3b687388bd31ad44d586fa8bcb20341e745e3940e0b1c53982c2858f0b1c50345df8d6a283a250c42b094116fe22e8a0e8b7b280c44f857f0b5516e613e82790791159e14085668b6f26b437d45b3931225ca2d7c6270ce5167e1a7834b07a51676507897915a625d22cdc8db11ba0f3a2ccc38d08c915be2d78a028adb22b44598a1a8ad7213c42983d48ad316cc501456784fe0f222b2c62711ba180a2b1c67d155a19da2b0c0ff02020f4a2afc79d125223e22aec7ef0fe60f3a2adc4590a7f0be417b83c88a7b0e5446c8a0a8a77280c1b48075019d14e617a82f3079114be3f688868a3f) (ReplayFast.packedGroup 6 0x1d0c39d421f843e1cea48ac18d122706540cb83d2921b01fc18c4481848e1064153447b88f61204505490b842e1b32482c213026a061229ec8cd0a7a102450548d7806205c441a45838b06172246ac8d511ae0f3a47fc89b112a2264501841300760aa247ec309064a245a47dcda70cfd23e632287490e7923de32785910e69034650180d71472034247ac40904f60fe2069c07b01a522f66c08d94917736046c848739ac635d2438c4b51aa11ede69f8d508c1b18343db486d993e32ca435cc9f19711ff62dc8c888f9b31d464447bd98ea323a285c50b18c905b60b68c408a2730a4620450582da30ea267cc29187512d625a84cf0a0a144c68344b5896a3502267c7bd099e21cc66547bd8f6621c465a47b38cde21b4650466f8b7221ac64545b98b721ef463b45b98a161ecc633450b89f2142c62844f982da13e461e449b87b6004c29c849a82db13a40b68c2a8057003c00683d7009616e40154407914a101c33747af86f222ea3d5c68f033e1f323bbc64f0eda161c39a46398c9a23441f186270c1618e230dc7770c3513ee3bb84fa8e4f274445e472593a21eaa34fc9d10e4d1a1e4e787248c63273c34f4447888e1ff2255c447176e12ac3d78bce89d3111c27486871771107620e86308f6b1ed431848f19bf23822477cdfb1c0d23ae6fc8e0691cf37846f748e59bc237b2470cdb70a2d237e6ce8dac91b3366c6d648d39b3a36aa465cd9b1b5523266bd8d8c918f356c6b648c59ab635ba461cd5d1add23062878d4a896732fc25948bf998212ca454cc971955223664a8caa90fb325c656487998da3202005c00b18b921de0058c5a8ffb2edc27444478ffa111c5c647fd97122e8a26dce5909b5144672b84da8a13396472e44f39cae39720f0c1e1188913360f08c42801707840058c46892f133461641e18ffa13cc288850903c2125c5fb47fd899a30c23ddc4cd185d136e72d84da8857393421546319c7618c23dcce370ff91076709841c8f6b384420e45199c1e146228bcdc30a2d14566e085148ccb36fc33287b51b9119963328dd28a1f343c287450d9a1a1432283cd090a0d1ede6828504896b144c3db87b91a0612d468b47b98f7234923dbc7b71a6512ce66984b289df334427744d3999a134a306ccc9099d144e43985130f76331c3068cd88f771eec6734873996221c664e886d990e21ae63987bd98c61ece626850b987213e60b68c2689d32f34255416d8f5e05b428584f917de2f2c274416d82da306a3d7cbb50d0f2e245cf4485963a121228ecb1b0909136e28e84db0f66399a26dc4db1cdd147628e86870f663992343c4db1cd910763438e27083a3872343c6871c61146628c8e25083a386a28cc6871c5d145e28b87b51b99145e3328dd68a2b14543da8dca8a2b19946ea450f8a1e145425a8d1e8a2b1ee4696450f8f6e34ea286c50d0a1e12d468e450f8f7234aa286c7b71a71141e283850d096a346a286c7b91a51141e3db8d368a0b141428384b51a31141e3dc8d268a0b1edc69a44b3896614143068ce08a0b1eec67744ef8a3213bc3068cde89df1eec67644d38a2e134c3068cdc89a71eec67544cf8a2a133c3068cda899f1eec67444cd899a143c0f08bf30a0d13360b68c1e895712ac286850509de2fc2255c16d1839121626987af090a133c25584cd0f790e561ca88d31415219e70f84291c4121966dd836b1b79146e0018697097a13fc28d455b941e123c2ad4527941e124c2ad452187b6149c290406d87b601cc03644df8eda137a3d6c0010f59023e1ed80ad011e01b23d4c9c909bd1e3e1ed87a88ec707ac09d876303ad18fe31f8a0e8d4300e43c745f187c61a822f5c925124e17c42f54863880e218c46546eb940615dc375457187b615c22fcc3db0bf112e600284b88acb0f8c2b248618d1e067c5e48bc70bc2176c3e6811914050fce1f98a0c90bf163c35684b690bb0d14520833e8b5b280c2d68a990ad1216e4418aa5111521660c38a51031102ae1f780aa88c31184507445988b2283a231c463141d1e0e00387828f1b00043c648578846256a3dfc8f9141512b600287be885b10b425640d381a6280a2d5c5ab140521562d68a02846700041194557812e28042ab484f880e232a1dbc3b7141504b61f1812c8713101c1c446418802190241cc3db00d903360668a0281af035c50140cf819e280a068c0d11405035606a8a02906b0f5c0154277800a09da1dfc3bf14150ee61dc8a0a877b0ef45054433884610ca032c00300c90fd61fa8a0c87f30fe450643f787ee2832301c3e30c0508ae003822a85830b0450343fd87fa2832418c8fb141520be47e8a0a905b23fc505482b885a2762164c2c9140d209e15f8a06904b25d4507482392f2283a004c00913bd20864b88a0e903f23d4505481d92f6283a3f5c977141d173e4b98a0e81e703cc50240f181e2281222dc45b141d172e2e58a048b930f6c29045c78b9e2812278c5c7140912c62e48a048933002425841e189e207845e88bd317922f1c21787eb03c22f442178bc717922f4c2ed8bb3176e2e8424c8b850b022e1a3f5ca03020e28145d88bb71742126426acb850b1a2e1a0f0c7eb09aa2ecc5d881e109aa2ec440f87eb103a12645d18b8909a61ebc24284cf09561ef42668b1b14622c7240fc4d517621fac5018b9d1742207424c41e19736))) (q (ReplayFast.packedGroup 6 0x11442fd89cd05fe125443b8169156512561f1849500fe142c50145fb80fe280c557859e89d7280c27585fa958b1da447b4ac1825e167a55bc8cd135225f2559c217156527a62bf858b13d2280a55ac76911f12ace09a8056892b1afc4b7807f140615fc3e942ff939a10e42258451092a2acc1f882ff060a273421c844b08a22ad401c82a500be2adc3ab8877030d2ade35a850a956b2abc2cf4ab380fe280a558c7490e9e061a24ac2ff060a0abc24a814b07a62abc03f8a02955f15fc35a89a782d204bc09680a7102a1d2c3ab81d48b1b16442f240b18162163450245858b0a269a552c9ab1041069e6248c4b033e069c1e94a9d86ee025419d477b8ba61dea54dc1850176061a54cc1cf017e074a536c241055d041608181051431097e175825f127928de0a783d2933f1db44cf49d5810e01c40e64615941e26ac30a49d1941e27541d389d10ebd2756507847908c2118c0d8853893a314e449c48a5885e13a40838bb0862f229418b48ab80fe29b423f88a594f60c622fbc58b0bed219e20083d490cb22944558a1a8a1715fc4e488148a0b15cc39f403d90ce30dc501803d173a14143638a2f0a15147628e8865146e35ac6bc8d6513a9238628e89d08f772194470466590ca1992306c8670f7512d64ed860c890b219c4ed8485096a3552283c9db0a0d1ece43384850f6632e2286c9db0a1923064ed88c0899b219c266449790ce125a0b6c48510ce05b20f0c86703c121c6242886713b621c23fec867090a1ff2337c867090a19ba54bc48510ce141254ac48510ce1ecc6594a8f90ce121428544f990ce121427c44e990ce1214274442f90ce121421745b990ce12142dc8c8e90f3002c43c47b58a3a1ed220ec51d0839146628e851891cf28dc47348e5946e239228ac8650a29145e4328db90a2d2a3651b8ddc951728dc6ef4a898aee15ec1e740d79406040401a80d69507097c19d4057830a015c0c54a7d940a071c27f875294ef1ac435987690c5623f41e7897903ce119a539ca4f07122862412c9ab13062092537c355028e0f4a1adcc990412326a1aac35506b62862536c07f08fe0c5a534ca0f0d6a26b4410463b941e124c31d4a63935618ac38045db9792176c5e346cd8d6a1b343b58ab30e69296e3b6867c94af0fd454283f694ab0aa4527c2cf05a22862526c7c3149722544414a49941a104c0b383f894870504521471b940600ec1b4871a942711fc5094a43807610640c74a41940e1f7c6b44a3188561ee432d8a30947f1bf455b86fa94771dac359844690ef1d4403f8a028017219c43b800b033230da005c4cd001528de5068dd9072a376a433cbeb02862fb228ec8671419121628e803f090928c672f84da8b1316142a685c887ff10841ff44e38b1214042714a2f8ffe3092515c02f081628a60a08184944f0dac42d42458c6609141e94a2586f222d41a240f58b12140407a425984b20d2c42e41079792041c5e3432f865e247a511c7950e552886025802f106913c62e5822509e1287e50185d509ce26f450eca9710a9175e2eb85d9143526f64de8a02928328142e985470b9515c62a68570881b25042068a0a84bb0974119432f865e245a50bc0c907a527566bb8d891b2e2752412c8cd1049285634083d4942701fc4f74a1199321c6464d44ab9b26368a223c54d0df510be223842f095500f628e803d090928266a18d528c6701ec1a78632833331240cc8c4a86bf367c1af8da09403188448f82bb0cf527fe6f38df293fb1c741ea422788ce18ac11349fb98921a5c62549f998e231e24fbc61f0cf60adc38149f584c60d124f9c61f0e020adc33d49f1849e0f524f7c141039d27b623a846493d7278430940f981f204a42b049e9820228124f3cc990e3a326a388cd9f0e2236824f2c1410779022604480aa93c731243478c4a844f089c33d49d591be23ec4708db311ca14544ea49e1812e0cea386c7070e190e063cf86111256207a16dc2db0702286a08fcbc9178e046408f83d293bf180c1e7470d8e1a286a4eecd971b4d276e67f82491a0127661ed83c893af10841fe49d591d6377c4e88de913a737d470149d18f6a146421587b909e6196c28849cf8e160f524e5cc791919250e4a18a0c8a6b14d441444dd89ba03d24e0c61f0e121c024dfc2bd05361c024dec4e70baa16c24ddca0d08161bc24dcca050ba615242e549b788f2116a4d3c54f0b91266e315855313661bea3c4c7511335120e241878892b3282c4a3895891431d2436148939126228432b49a5882600ec15349a1879e25e407a499f8e92266e3228740932f10a41fb447b88e611ea122c24506960c82091ca0f092611b2090c123024228624c8c6510e69263e50784930c79262e39a8ab30e75261e27080f492f7085c39d49798c9e19341e749778ca20fd24bac169079125c650185eb128e13942d646498c9619241e7496d8a8e1c4c37e44e389c603d24b0c6490be1256e50185330ba615ba4acca0b105a20bc3cd861107a9255e448889d0cad255646788d1079d254e3ca878c9293151c38586ff8e062abc37f4947925224ac1ea4197832e00e442c447b88f6173a4a1c3f514b60ff21c9c39107251c6e50182130e3524f611d82329273283c23c81b308bd24d623c8077063118f631e8a0e9263283c2498459036b06dc0da83c8925f08fc11947658eca) (q (ReplayFast.packedGroup 6 0x2c0610b8aff8e722af439b479192aa1e443c64af9941a104c57c4afd8e722af439b4afb95b61b763e186dc95f319441fc4461941e116c53f846095ef1d843a3873a95eb0634519818a95471cd4551873c95e7052c1e94af1839e02040ea4aef990a1c3c576cc8d194522965018b9d11491c865058985105902262b0808883d707ac3904aeb940600ec10980cc95d311e42324ae78d02187c33d4ae5900220141e74ae3900a15442e447159932326c38a871f14350976179823b04f20972557c58b155d18266548609190a3232570ca0704f612fa559c947123d2abe40188b5101129c650382c514e21b222e6c5cd140924be12d82eb125d292e3fb8a4a948f28444f383d4934f1fdc415c8991105086e10d85f6834b0aac53582a880bb016402e80cc834306840d28a18827302b405783c88137026c50581390896026c505840909a11f961b28a18813704d404d458d82561f941e9413386d6221a04eca8b1bd1026e22784390136027409983e3139a20ac2c685910b1e235417f482b813a1ad44e68815042e1d5c3b4898a8f0b025419f475782d204c2330c74d127620aa2fdc07f01a90f6636c88830f86185a1e5c24107a504ce4c18ae2813b027404d89cd0872112c2208451089e1ad409941dd94d60c72099c133141604e40998a0302d20774501857f10290f1e21388f483bb04b4505874b0eae1d440ea80a708160ef455983d907a504ce50183cb140604d409983c70e961d5c0ea876902d204b41f188f70bca25f44d681dd140d04ce0b4812d12c626044c285fb130615fc1b58321155e04cc57345fb8c6a281c1e587470eae07540ee88b3115a195a1e5c57f10290f1e09a83c6813b10e404e8135078f233450580fb048d0dce2c8858f079d0a2e0788a4701e503561b588950639027604d8441089e0a2c2c58a05140e2b94227844101360f8c145858d0b1628142c8858f089610e406a809d051616441f1858f079e113c2208439013603542c6857f1406162c50289a70cc21e341438ae9089e11442258439013628144e684a3094a281c35a89ad12fa2b8c2fd89830dea282c1218409077a032c0ad83cb078e147c2b08785008a00dc032837315c12ba64d48a2295cb0cfc04b80950bd12b860848a18934f113c2208439139a026c1f1828b0b1a162c50285910b1e112c06a857f140628e404e82ff130603ea04ec3e3079e281c04e86610f1a0a1c4d38429084226ac49049a788260fe2365c429084226a449046618f4e18b6131885c81ab16441f1858f079e15fc501824914721e5c505813901a90a2e5728ae10136273421c844b08821144227828b15ca280c1f18ae10bca026c4e6843908961104228844f026a04cc3168965134e2b9a316c6b502d204b44be89ad102a085c3a581d503ba281a145c169140604d4503812d0516259c4d68ae90e961d5c0ee81d4851704b431683e30bca04cc35a897d0cc2085c3a581cf01062bac1e780fb0826260c0c2832105160dac4418309140e1b2c48d46618ed21982575c5c9012e154419f8a0695d3259c40a41dd867e025c0ee87690c250cfe1a08a71067d2b9e0b4841304820f4c559881494730c8451c831a95cb27341f18ae10bca0bfc04d843908961144227896515ce2b8c4c48983141604e437a8ae5139a1da44c54ae582d2102c109812d077a015c0538ae495cf10e4227844b01362b8c4c18a0b0272102c1db4ae582920f4a4fac7a713e92b8e1b4807f0639192e1b5864a95c3273435a8ac495831dac37d465f80a2197a556c36b1105125624a8a0a9553098c1308a2392422ab448d49e9812a0d023a4c74b0a6e16aa098c41302611d1636482c70852098c48b464b8eb6221a2fdc6af131225f224ac7bf155220b217fc6b5135625f2125c00306b20f4a107c51f059104ce3b48a22826300ec0c2410384f61d1206ac24b01f5029604b80950bd1027e1bb8a9d0676025c2f4409b87c6273421c844b08a20bfc209809f07da02942c680d50b3e04c404d864a814b027c1f6841305fe273425184a50872112c2288103013e104c17f83ed139a128c252843908a202941f684a3094a04cc4e686450ea21ad439b413380721d3c42c40a5940600dc05241038206083c4d3859e8207280c1f1859f026204cc2fd849502062b0401d81570311192e560812c81531e9c3c6409b8136167c2fd80a90779164e4c2897c892b1d243254133941604cc268420f8d5e04c42cf411b9406046c10780cc814b1d3c56f86af1562205204fc41305fe273425184a50872112c22880a507e2027a06ac57f0b2627a406a4131826204b405381d0813f0f8c57086af013e1abc3a5850a813f027c3a786af092a164c4f480d4813f2b042cf812d01522ad41de809f0b1a17ea570cadf026a280c0e782170d6a142a56fc13515bb084c0e74adb8afe227c4414ad386d22692567c7c112a50356501803706d20352566c6af0e9220523a7c1a1034a02ca24ac7690e761d2c24a8ab0813f1abc04f874f102902960b483f8813f027c04d8057031602942cf4acb8436073a511c6b51315192e4b785e50c961cda43bca0b079e235451145fb8d5e261446689ab12f9040e35781031029125601a8a0285ff104c17f410387c62b044c2874b0e9e04b446689ab140625f42f2877711ee167c0598a050ee2029c052810304550bfe4e684390896) (ReplayFast.packedGroup 6 0x2e3662f86b718c1250e506841312852e2e1ca89769713357c16a8d60970f00e416981a4970b00e40814b83813a37d2522c369148903ee505824701f525d60b58974970321b425a4b7d9416091c5be4b7f884a02ca5bec473077d2cce01f85aa957b091c1574a45806e0ac24f2c343148a0d12191c59f05da0c8a4a5c61b034e042c588435788ea0752194c32906ae288a455c3691155251630d8a051766041c27c4745940e0ddc0288744926715fc5be4745940e109c13d882689d3186c27488a48c372e140588b868aab124c2aa44c9912a038c42d44959236355a1d4ca0b081627921d1c49305da11e42df8a870c790e0e049833a864f18ac1978a070e8a24cc51186b5141e1e8c506827b064e10241c7855f0d6e2af435986a3160625e41eb8b3308ea085c1d443278c560cbc5038a0d04f625344998a23064e1e8c0ed84950f7e20b40a18271082a2af435986a3160625e4264861b12960dcc1c189450f861f741d189a0925f0e3c43e477d8a3e07fc52743a9828205a40e78077125d0e8e07a8053140a0ddc15f438387560e8c1d483830ef913a6274842f0bb62eca499c1c703b2251c4998a0b141a1ad4507838f081611d44f24b7d8ea21ce2271c7c309c52dee2a9884a96f3104c1fb4ac7923a2b1c48f472b82860504395499b8eea266a455c247115521a62d8856f160a00fc10b818490cf0d6443488668bf3025c2fc4b77940604045b24b758e9620525b9c6af10290b966af82e51ac12dc62698ca3196d2dbe17583c894f70cec53d833c903b20744104b6d80721d3c42c4b6b8b3e09641a0808b07a504de09b83b695770c64042832089a7276c26944b593b612d2277c9db09dd22fe4ed88be8967276c259487193b621c240ecabb1039219e43383d296d3094c119446f88de10b25b3c7750c56151c51f4b65940600d40684b6386f228940378af296c3193426f4b5f941a0e6c1fc46e38f861b8a5aec40b07f101be1a2806f06752d6e6ac8a408b67283c3fb85b296b301dc0e74b57941e2724401882096ab06cc17c809100d92d4e3ec8d8e93f3329c304870f13f12d4623f81ce872b0e54506457b8a0215ea4fbc9f7154227ca5a7c76916060f3c3128702969b28342098976969711c42164ad5922e2b5448c4b498d461da455a8aa711412d1e3ba862b0e092d164c18ab693af28344eb8a590d812d0e1ec86bd06e519f633e867b00a610a441349a586d622544d24b41800a0f524cfc9c90d5e267a59fca0b01f6102406183be955f272430b8ab695231ad459b42ff93920bfa51ac9c9155d07be0f781e914310b1650382c9146a0b124b6c6290c05218e501896d1522256a2f6c5ed10c5276e6628217198507864ed81e114be30fa0f0c1e118ad297e6248c4b14be30da4c3cd731ae20bc22bdc57b130d207e40f8ad50e55179e11783d48297281c12a834502960b1a2f0c5e10bce0f5259ec07f0426073c530ca6103992cee2148421123d2ce62a984f0966f1da43288734966b22541b580d5028e0c62599c3fd0b22239a4dbca0f0a7226da4ebc39b13ad2c960b588d6961b280c1b4803b0b690e7609c839c905f282c3df8ac3105d212604b826310920ddc19d4b078a56172255fc3d303d601f4545c071160e2c340554a7d984a144c6298c55033230dc267482b81c620aa533c9b1001129564da848f122d1e4e3c980e30f1922ee09d819f0315140e6d18da50fb2363c45d40538a06014c5024a4380fe073a4b6c96d140528f63ba846692db14cc2e985b0920f32641028c9a863f0c7c51e8320915311f4216487d941e11d42304855915221f464c8c9b1922299c642426590aa09942d548e7939a1ce226aca0517621354217440388062952472c9070cae251c484896c8f771eec47345178a2e239a283c51711c9134e2698506899b133462b49db83c23162473ca8b11cd143e5458dea8a1b14344ed850f1a9928862868d48923714346a345159b6a14523a2c4291419178e2f18744857f281c48f891b12a2098c15f4611838a18423c8c7a30f210f6655f83d881130084044492f90260f241c9892e92e70de41bb8b2f140924364538b24878f0f1c506464788fe2432282c76d0a09138e32384e292bf071453e48f58426290a46bc0af144120964128a0e8d5b1ab429685828b0b283c4c188cd12e5157e47a8a0c89370a0446b43a18abe282a1cec00d093509761d0825c84bf09fc1ce825e8a8320142c2439187220bac11f87ac8a4b1ab42a085250b0511de4e6847712be117a289c60d0a252cc61758346965f22642ba888681a7034c501460b8d4e182a3acc6570bd61d642b74b2d93922b6a595c9890fd526b64d687ea82ab055450c4b298d5e173a593ca0f0ebe116a592c53716471e7c4cc8828964315fc3c4c7690d6a1e2258fc40907e92c766d985148c231844505441b883610b2308c9470c221efa58dc9290f4a246a58cc32f07a92c5e11782250cf92c561cb83990791182e2968ae28b03182c0a181d08a5f226429740b1816216045014b138f762392588c4f9151e1b1c0cc8c36961f104c52781a4961b019c03581d2951b368c332ca8d1b621992585c75115fd2c265818734960f021404c81d28fcb1f94539407180e2021c0e94b05940615bc54885b0942b1a1450a4b038d661ac41e7410b8042007c5e48bc7023e042c50185db1409)))) (q (q (ReplayFast.packedGroup 6 0x12d2599cb33140530f63aa87470cad14564d987690a290a6614b8298801326bc004436186ce11e4187836103de0742599cb33055530ee651886a953f15ac4a3853310510b8e17181ea8f3b15ac4a3879d07a91ece50281c7153d134e3d984d28e931d245014c3988e614e45324abf8ec611e455f411382262f1a5ddc79f17562eea61ac10501a127be23a89ee893737c45058de30e2e126a619c56b121930c636387bc8eb31d6450148458a0219ca421c84510862b523cec7a50f3a12b25bbc9b30aa61dd428ac62b147d12ae2558514945b2ddc2cf4189831628b40c44c2f84c601ba53eca7d175d30b62b9876b182d30ae3b48aa298531c3c651405f80be0d1258cc2611631308e27f85c695032a044864bfd9792043c5e34b89940e363c5c4851c90c31b1c4308c4a94a70ddc5fe43bf913214dc4cc879710520bb461143b994160efc52983b882232f1c0888bd4984f2c1c1e74861984a2182436c86d0969308e54083448f5f00142f047278e4e1eba145c28b140930865cd8a03184a28145d885db130d303e01982aa8a1f143c6fa45ab807e16aa436cbf910d922965cd8c25181e1b1c00288a48edf34f45038d4f0fbe1dba114c2290b55307e24385be95df2bbc3628ca2983b114421c81ce983700bc1e4414f8076053a26ac4d509d2235c5cd48618d8e261c4308c48983332ec2774c178d461d2c39d435782820d5a60ac2b912e60fec5014af38ed22c0c551461b8c36133a541c48f079214fc541405f80de017c5794c1398a62eba608c9fb148d303e5cd8a03184a1b1c4c389e30bdd30361668a6c97fb0be45fe445d88f21172605c7ab18950e0e17c83828d4f14b43534bb79aca2eda0a6c255029a0b1a604c0790a3d150e2a18520897b12f44a342e385c607ba603c1b103660f22035c06b01320cfa602c3790df1300e0d8844d17a5300609d818c8d4f1a9c2c44bff86ca0aba25bc6a7096d09de166827697fb024419d4a518d6605120e8c1d114a2074a5fdc6c718f52fe636387cc97ef2bbc65186c706b6069a433cd9f1b420d7c433486f9a8a354a433c86f10cd2fd66b28bb71b052fce02b83d285471064151818497e319544be4bef89fe19d25f6c22713a52fae4a3891c97d3281c12a82cd058d2f9e5de8be5800a291a5f1cc491896069c1f78bc2947b2ecc5d885c514792bbe63d8aee972b134c63d8cb715df32145778c8d17292f8665b84d297bf1b1c63d8c8c97bb014c51e8a0497b7096c19d4bd980720b4c1554bd79736280c5028bb10bb61ff2518cd9711be23ec5898b1d11d602746fa8e030a3228c25eac11314312f4e0d9844907922e9612d82329697121c235845e963301bc28f4b1584c60b1a519c21516950abe1578a330559280650584750282106458a83b693a7280458c48e1941610643db449b91d602744e988e080930124057849a8cb7196c1e44031806200aa145c0950515036e02980da8d5b08641b78b4a8a9f0f3c2a786ac90e71db42ca8ab90e7121c643887df10e51ede5d28a0a8edf1edc43940098ede00225e7c4e50baa16b2260c6250c050ba626083d509fe0ba25a2c6b3179d093612682690df9054601f81508adf30dc5a24229845215ba5e8c8990b552f3e2a88b0685330a6442c4bcd842e1cfa5a2ca9711710d666cf83591b411fc63f88b4493e327cc3d8832f13e21bea45cc6c7145e261a2b8c8b90011092e6cf8da106be092c38841458a5615c2096c14502591b2e32b86ca97971f340d386c6978b13fc1ea4bc38d1e1a5c1ea4bc1842e1d445d04bbf8eaa17aa5decc990412326a54fc77b12be13fc54f85c6844b326465141fb844a16c40fd822d0ced0896112822f0ced2eee2b58828929705044a54ba78b5a00fc5d34327864e1dea5d3c569174e15ba276cb050b6213b40c24041805a01025dcc8470c1d1ee627383d48ddf089c1ea46ed8dde1bb448b465b8a7e1eb20aac7b90cb5054615382ab02a205525c9c8990fda2c425c6c425149d2c462ba88b51111276e3f688b5165d252e2418983076d1cde10b8736914b2e344a5461b8c3622924c3cb8d0c362c4228ec9871726147201ec61b171a00f2470cb9311c121ce4c38872890b2e3430d89db09091ece30d8b8d0f6523264c388c88ccf261c333416d8c3605b2438c61b171a21c23fec61b171a1ff2337c61b171a19ba54bc61b152d2a5630d8b8d15292a3e30d8b8d151d13e630d84f8885f186c21746c7971a1b1a2dccb8d0c3616e243ccb8d10f1002e5c6800b18da320a215cb930855196e5c9865a976f261c6bb4bb5971a31aa5d7cb8d18d12eb64c38d7896672eb459982ae975b229c27685aa9753050423a83c0906b14dc3a5880b045216aa405c74b10162ea42d64041808220d2532ca0f08c6299422d4b3386d62cca5d5c62112562b1a4e7c709139d2ea601f8ba786d60a9a5d2c14108ea0eda518cb93083a28c25d1c6c519092e8609d8af5173f03140ea4b99890601fc18b4b97941e11b40d8853e972b329463887cc859700a4165420184022862435c86b09a52ca650789851651053e20c8184825f053c06583d2825b04bc09642a588320a92595ca0f0fee2caa5a8c14116a12e4e72389b51c912e4664986088cbf197c5034b8f8ee21cea549c9790eda1d0223dc473141e120c23d8ad90fd515a62b78a930ad10826104820507a5) (q (ReplayFast.packedGroup 6 0xfd40b58767035e149a11cc05d141a0a1c4a1876904661a8c209897707ea05ac3b384290ab614fc23686390c56119c4da88fd147e1c040f383cf0d9e08e439f42a38f4a2b52119c233072a127c15141fb92f207ea24fc98305fd0eae0d38c128707124c1c142a380ba28341438a071c1631c4392871704660a8c6c782af05c7281c3ef8d4f1a7a309424b81e1001631f442a8427186e30fc1f482e3099e2ebc63c8c930c1223044638e35071e378c6f88c85191a0aac277891b1aae35a44648caf17c2350c6a98daf0a390d86176863685c710bc27484d517622e6c4b0875e854701745068a0708521c9411983e9083e109c21282a2855f06bc2098bd9084a107c1b082e3055e0a9c519820d171a00cc24489d085c706bc55f82cd06c229b2151c3950c562b1c4928927136623f458d8a770ed22eac50382870826245c327864d12f21f141b983db0416154462087c90f8e14843af8a030e0a1a7c24f83d5005e00c41fd821305460b8c39184c510b2281416a839f0756146a48bc62b136629dc3b4822713e206bc1d14233846623344c182fe8467017450682871286104c1fa816b0ece25dc39284290a7e11b409189b514ee1da4233862b044e079c56a89f104c6255411989d88e4b28342108a068ab7123c5cb855a899710a4213862b122e23f419784cb0e4a1f243e281e703ee119a4e0ca05175622d456387b31372251a346c703154227022f0cbc90bc22f1a345c68b0d1a286a480ca03114e13843a448fb8f9a2e041ad8c0a821f2e04508835b18162f245e385ef021e00145de46e9885e13a45d98b9d0c171d2c282452d885e133a1b7cd6917690aae5778bf719461b1c0028c10854711c41b7841a83a711e403f81d282bf11ac082415b91ae258432d414592aa2402089c2ed01660d0202eca0d07ca0f7c3db805d1306042646682fe80bb28341f283df0f6e281c50689cd00ba1a8c5628c390c7218ac1f58109140626941f2842907da0514089858b140a280c46b821312c2196c09a81308227220c44381130f820de41e7852d10be2c8c04b82ed06a20d0c47d833e828b28344e6805d0d4604241f58a0315a5044e4d9860b11fa0f3a084c57f16e901760848a0d055622541f283df07da0fac4e6876900ba044c503405d91061f04371873512f20f6c50382130076241454d865b006228140a28589010611e41b4805d056104be03587aa8227162c50289610426235c32d8135026104261558c39141a382c1f2842907be0fb41f5815f140e107c2138caf139a280c56d857f10121f0c3e08af30dd22f84612849703c231c463e8b9b09d2144c61b84cf175e31e464986091832288400588550a1a353c6ab88c3148223243718979028a2ecc4528a050a561da44bd8c431b1e0de450388950e2e37c471a8daf09461f5c3ef85b1021206bc1d14109990a1f340848c7117020d6c1008113181504266a28d53176e0c246f1814117520a8c02b8af5030a00cc601835702b604bc08486f691f726d43ddc26315a91bde5ea8a72861f01140324309979e28c2155ca0d07d62b4c50389cd141a0f7c1f583ed08520f9461c8427188a30546c78c25092e30dc61f862b0ed207840058c7118fa21546578d3d0a12353c3ef88c71c6a382c6d78a03173622642bf84e91106221c2678baf18f2324c3048c191236355c6b488c90dee193c3748be11a86354c5db83090d6e10fc22681b117a625ec01982ab10b22a6c15a805e86131c5c6f88bcf1b2e237c47d8b1d0f7623ac3da842b09b6055428c8e031bea02746f1814108ea2ea4496830f0d662c0c4aa8308861f25ec5d081cf15e2147c157830e8def280c3b48aa30d6e29dc4da845c8dd3193c6388c25092e30dc61f8b9b09d2133c5d78c79140615fc3158af714ee1bdc3748c4695ef2bdc40a8755189a22945d98145116e22bc4bc89550cae0c22626cc7118f21ef45774c47990a326c576430986122472622c62b0ed227344d98ad504c61e943d38c431406269410983fb00762a6c0c3851f120a0fbc5e1867b12f20f6c2c7888705da22d41198a0511ae0f22621c9b30ed22264105857f12f2220c53b8aa28397084c0e58130987328342108a0697ff36646d34b459892068c62544b598e219bc5c08ba309690b8e1718bff03dd1df60f38b0285cf066c11542e383de0b9c17145778efa07f4527420b8aee2d12100cc991936082c1004c0b984a2e0425a89e7175b302c62448bf98922f0c625439d802600541ce47938f8206ac3c9479182ee06043c8450d917e1432259c4b30a19230645f88c08a1312cc460442b88561422279c42b09e523265d688c8979f2eb46c44bb5975a361a266c4cd176907860f08bb489df32f42774baf98aa2eba276c4ed14052e9e5d38a02955f200c5574b63916a2d8a5c7cc39141d2d2e5a58a0e88bb11745074b55979e280a1d1c3a3141d15562aa8a0e8af7193c2bd499f8b16267a308c1c90c21022600f80888f8b0a1c3e246a78ff21a9a018c0af006115a62b48a02914702c45c745ed914617b24b0c0ad16a918a635888d10c522582265c263099504be04c812e98831acc2a887690c1d12c627f84b089fb06cc03981ce89bb13f426e47af97922f1c3d7811e9583084c4f7484f8aa62b023f3c7e7109d09b6563826d0f412a5623a845a84a30f24128823280bb017419144b5952a) (ReplayFast.packedGroup 6 0x28846a28d5716b6354c46188c908a9043e6428c71186e30945cd84e9099e043c501424b9bc6363c6cb88df1626126c1ac8b1d1422241c1258da684d728340a88a0301562b6c4e4805d140e11e427a8461036606c41e4816b08261bc2118c53310a620a20fdca0318821da44d9862b15aa1e943d3884112f2183c37e82270cf62c0c39682b709c209941ea41e3941a1084503412f8c3e09cc33a82bb105d02ae501857f02a2225450684290f861f0450384210156243454086390e920f3c273885f077e04bc1768510825f294450240ab941a054450384210f821f0c501857f112a1e7c214805d015628340a88a07084a108420f8a031c1610a402e812f072a0fa41ee81e307ba0fa450384210852205c5018c37184a2e6c27484cf1b5e0e3c4c18e351bc60e5424b81e1187e2ebc63f8c7118f2324c3048d4f140e1f04143857f001621546d081fb1306120c28e81af0aa907ee6c782ed06ee263c64286e3191a0aac277850d195e2f845108d571186290446488cb1626126c58e8da71b2e2f3c39381fb0c561da464281ad03b2279c2a18b8112f21f3433989f10d8e014c4da814b17c507ee0fd8a511766043a0fdc62b0ed21b8c17683950f821f0c1438979079e2f34339896d044e19ec4f8872500a6050c45d89b500fa052c5f941e383c607ec0d784790eb2124c17683510f09078e50387c10f8615fc44a879f105211e404185330a5625e41e7826b035e1d6417683770746124c04a851b07b227242b281e306921cdc2c0842d03dd04be09786370a4211e450382ed06ee0d4431786e30ed218ac084846d09f626d4373412f940e1f043e18287140622543cf812f140e08c40b5816909ed08c6143841307e904be414852b12aa0f3c1f1860502d6196c0d982e3136d02ae502869f072a0e3c1f483dd01560f741f483951406281450384210852260c4c689930462120c1ca8a050eda1f043e1857f010614cc2958979079e189c2d789c10cf613fc4e989b5072a281c3718bcd12da050c0e781cd0316114c097423189da06bc1d140ab815620a44de847917760bb41a88231092618ec19f83d9139218d404b88b7115e28943c78263079e0dfc549469f940a280c3e2869e877f15ac4198837077d0dfe3138c3d123908c644a8a030afe26f43cf88290eda1f043e186e30c56294412b8979128e27c4416837f127613b2055ca050eda1f043e1857f010614cc2958979079e189c2d7867b09fe251c417814304622f3445d818b00ae1eac2cf847904d602340f689d5015513b644a8a030afe26f43b687c10f861b8c3158a5112f20f3c5e689f10cf625b44d8814309da062c34c85d68f8b11e43e2469f8f861a7c52889548f8b0bb4317469f8f8218ac528897905da1a7a1afc737039d0d666f18df11a9e2e2424d8d53163a35146d38b8106be0d645e541fb940e1f043e18a030afe225428e86e30ed218ac12b837710320bb41a887bb067e18b404b891d0b9207ec4a347bb936a1b9c52a47598f821f0c557855484d7189c23c8a070a3a1b8c3b4896d179a089c33d82ed028627c40e6818b136a04ba12bc26b04ae150c5a7410f914a1f3408747279a9e281c6a28d530fbe2eda392c62709060e54371876912da089c33d8bcd028623a44e9818b039e24744da87ab08a630ba290c7c10f862abc29046e784c61bec04b83428d3f1b8c171876908da089c4da89f08c6f281c143863702d605a427b463788260fd2302c41307e913de27b81b30cb514863e1852112aa31040d783a28a4314740d783a28a3b1f0462086e30ed218ac4d989790a41146e24989e88a230ddc25bc62b096e025c19f8343136a1eea279c2b516c5115638b8df11a9e281c2798d5f056a2e2471a844508aa25a44f5405f856a0ae402f44f78906260c23044f39b1e1c5c6f88c37190a18ac47d8d451aa6147471a844508aa26ac4b48ad50df6098c4f04151941a054413d8a06898f085c24f43bf8c422b520a8ca0d02a22b4a1aeca9b07a50c0628a89b30c56210456a42fb8f2e02a2157c6050c05078e17d83010681054650684f307d2280c2bf8899055e1d2401f841310b210a41ca8a850e960f9c40588350d46281c315851105c618e429b8b3305720ad40f1805d0df2220c1ae89c713861d6459d89b5077e05441eb83cf098e294439384f682a30ae415a842507ce0e9c209875f0a7e06cc22f8b4b00be11c40cd81508a23146c56342e393060bfa157ca03113215fc0f182af1392220a157ca0d09e61c5c1578a0d09e62a140f18510855f0f9c503805d055e01746c78c7107ce2a1470582e28a43089c4f8451194062264214862b10861be2279ca0d09e609ec50344f380ba283420983f502d61d9c50384f3002a196a27dc46d136a18ac56a44f380ba283420983f502d61d9c0f183c90366280c44c857f110627244db44cb8c560cba11cc21f153508ce279851083c7078c506828714062b4a0f1ca0d050e2b4c2bf889904661d2401f81e3050e28342098835098e13ec3e5853704720e3c1ca89990f8a1e5c41486110ad6132a28dc9991256251c54f88ed04d21b9a265c8990afe08cc3a58537141a08e45428769072a0a1c2098749106a2ccc01f81e3098e13ec3e58a070f8a132c15c82b5136a0efa11cc2330472266408444c58d5e1d2c285449f8d461da439f42398472017450682870826))) (q (q (ReplayFast.packedGroup 6 0x283c1c6848f0b7d056e25a87fd0e1e2e020a6c3150ef9043e27682e10d6e150c4a8862b1be2309424b8c37187e32140f0800b141a382c1f483ed07ca0f7c1f58caf0ed21ad435186b1141e38d463889cd0a6a1edc63e8daf08ce19ec38b8c9110aa1fb43fa837301c6014c1d58d8f160210b460c8a071a9e22ec5028bb30a1a0ddc21784cf05562f845108d5711862904464810f140e050423a8ba900ae2bc40a683d2821f378c184810f140a056c09a8756821f043c39343e98a8625446128497186e30fc17086a309da1ad450787fb1c6a1ac47058a0d0d6e37c43f680e3085a281c6a78a05176629e42dd842f1416378c2678717055632bc5f084fb07d20e941d3837f021e35146a98daf184a125c61b8c3f085e133c1558be11a9e32140f08c7118fa32441d584ef1442355c520800b10aa143446188c9171113ee507845b08f10ec61c789ba85c3283427687f7141e1fe43fa89790ed218ac20982e1139a0fb45438aa311ee2384501895507b200ec21e42e18a8625443b484ed0ff21fd44bc82270fee1fb43fd862b05c20e541f489f1136a0ec4209876912da050c0988a030afe2f340c2803313a10ec607183d713a10b8650385bb1416109413d841312a21da423380530c5619ec1138a0f0f5a1bc423684fb12ea26d4243826303661ec42c086fb13e611841708955049e11c42c8842d0e7e28142ab86cf06ee156416386870c622e342bb81a30e460ec434e4131842604c22ddca0f071e26ec43e87ad0b5f06cc4ba45818c56089c197c6fb065e1c022b2c9ab0c56184c5318227065f093c1974543940e108450645358c9e038a290c9e70a3b0d6c5d644c78ed2085c2638aa70e7909f613e8c0e875727e41d589fb1825144632789790b361a0a155cc71190a2ebc4e582aa8757329c5f283aa89fb15ac34a84d689ef084c51444ed941a11dc50786b5104a282c20589c909d90cbe48f832f137e0f52276ca0f0d6a209450589ab0f161fac1ca894a89c328145d9810e8757329c4fc835b0755136e5238003177912de5028bb110c110ae21584da89371d2c2bf849e88ef02ac505838f08161eda135c7690d4609aa088c111179111be387886a88ab25d41fa443b92f21cbc37543e7838a1eca1eec937124a20b2055ca0d0156109c50343bf8eda21121d0c9090ce902ae0978a0d015606bc1d143599442355a171c2210455023e0db808e843b0874237426b8c3e1c2434642678ebe196a12bc09714f5092e429853482a30adc1ea40ab941a09ac70580ab02a2017417183dd07d20e3c1f383a7074a0e5409787691b5e18ac44a879f0852281c1ac8479049611e41c783a7074a0e543b4862b042622543cf87c30f821b8c1bf8a050876095a125c6f91106271c4e183bf1386271c23c8d4f140e0e3c1d383a5072a04bc71a87690c561c5c1098c85184a125c61b8c3f0f3e0784005898d133231c463e88551922099c5028bb1116a10b4457842f099e2ebc63c89f9191a0aac277850d08ee1e443c68455117e1b1c3e68caf17c228846ab88c3148223241258bcf0e4e2e0452383a10e2911de581843a877f0efc1d383a506fd0efe50288af08ee1e341df882f123e10f44da802f13a111de21687690c56084c3cf8b0304ad0efe472865709fe1a4433a43a189fe1a5433a4267874e0e941bf42578742151c2a18257169e099c41443a1874200bc1e483db077e18e41e7443b872a266440d83bf0b121d7c1e7843b07b10e86109843d030e20bc1d08bc317de251a22ac7690c5606b4472891f136a115401783c90a7e06cc23b44558ed218ac109843d030e11542ee87130d261e0c397867a88ab195c50d8937106110b63b4864f0a02119a1ecc97913bd0efe1ed84fd12f20f3c0a1860286ff235c1a843598b16281446b835192c20f22171c12f0ed218ac50680ab00ba281c53c847905da118423686b7036226d437d870105c6093c502841314f218ac21489770de2119c113816b02d214044a3865b0a7e0f6c2368955136a2cea180c9c7116e299a171c9610cb605ac0ad415f88e2057a139caa10e0509ae5068421140d07ee4aa8acf079d078e4a38955123d04be4c181088157280c0a8805d01562b6c4e4812f03c60bb44c741e382a2225437c8a030afe24045408a0d140e1da435183790852108418086390c560bb425b83cf12aa254c3dd89f4825f2834501815101562b6c4e4812f035e0e8a097ca0d04d60e3c6f18c25092e078461b8c3f173613a42678baf18fe31c463c8c930c12002c42a8c85191a0aac277850d0852054444a8a030afe02ac37c8adb03c607ec3b483791b5e382c02e8d4f04e628340a88895140615fc0558adb03c609ac1ca8d4f071e309424b81e1186e30fc5cd84e9099e2ebc63f8c7118f2324c304800b10aa321464682ab09de14343b484290df207ec38b89c91c6a36bc705805d025e353c506826b07ba0e3c1f38c25092e078461b8c3f173613a42678baf18fe31c463c8c930c12002c42a8c85191a0aac277850d0852054444a8a030afe02ac37c8adb03c607ec38b89c91c6a36bc705805d195e2f845108d5711862904464824b179e1c9c40d810f176628f42dd872f174d04be6578be11442355c4618a411192092c5e78727021e2ecc51e8a510b7617143978979025e256c2d687910f7109ce5028bb11842176c6578be111f6) (ReplayFast.packedGroup 6 0x196c4e680a50bd22814049858b133e2d844ba869f082600ec19f808d0d4a040a02fc1090cb6113c220845100be0ddc40587b30489017e084804104921abc227843908822a1c4e68a050b16267c5b0876d09be1ddc40a8991043e179402f837903120a1c51380670136204c1ed89790b361e341318a7b070608e20c4c04114d628144e686af16c21ddc2f2818910b611042278041150e04242c5899f09be20543b68991043e017c45788b70e9a1d94124865b09e61b741ed819b07be1f44206804104921abc32d844f139a26144be865507ba18cc1da809b18360612206ca0b0c66026c39183c8848b026c1dc4067869e019c18e4239812e18620cdc0c30816282c4668692831311042278041140a273454381090b16267c35784df102a1db44c8821f16c21ddc2f2805f116e1d94124836b09e610341b58a05139a2a1c220844f0212162c4cf86af09be20543b68991043e2d843bb85e500be22bc3a68765008209243e8881706d6107c1ef844f140a2734084858b133e1abc3b689910cb610e425184a50c66026c1228239027a00bc0c483c9033601d43f042398d5e162c3b6899f047109161b5899f0b161abc3b68991048a00d427b4817941626141ee8bf0881b030c2058a0b119a282c4ab840c8fc302cc06a47d1889e28144e681090b16267c357876d13221ddc32d859b119a0f6c505863301361c8c1e444f3882600ec57c8b8705522a6c279405f91022024443828706d6104c01d8af905522ac454d805e8d27195c20643b990261a4a0fcc147024a2892084c4c5140501b6213827b149101060208a07098a280c03684c5140601041b5844f087201fc18c406d84f62692020ca07089e10e4220845100da1fdc401880d021228141bb87b3013613145018a391016204c0204109939a01b440686af101e1f8a036c06d130a0422061c65107f101b64e6806d0fa210e45438a0b0772102c1db80c3098a280c3f089cd150e281c03687d1141613145018439081604dc32d844f08a2205c32d8a07164a07e240bcb2502720f2403988388fc32814357844f0872128c2528a87139a2054566876d13220fe402e8a390b3e00d43a78ab080db15fc501858b140a281c40b8b250cb601b44ba86af139a1f8420988190ed223e240cca8708ee0fe23f0c65b089e10e43f08a3880db162c502857f140602c42278451012201b240bc27b140d04de09b8a0a83f3022c04881f881f303e450247e188a2202c1a781f88083196c22884c51406202c4ba86af094612944e6834f069a026c09c83c9005e01042cf88170b1e20543f08217080a30d240bca030d5e25e43b488f90e7a085c0688a9b080a0412405c09107391de655d877883f3026c1e441f5930a1c82044c08903ea07e450c472190062ada206c721081a0fe232dc23b002e004400a8a870cb6281a3fdc07d07a601fc501857f0fe3205410b8751166e2e823f1c97909bd035e2bf80b11406084c54c80d707a51f863578815159a085c54d47cb841a07523e4c62707b10f36505814107991eb612083228d4b2a6c10b88148a8727344e48a648983085c3a58b0c8953150c3f084a8810b0e943d64067810a019c1a0431b8d4a13020eec1dd06351f1e04c81dd01011ee663c8c9313f11ece00f80190116167c1a040818132020418d44bf80a612fa2dcc4e90c1a30fc6098c7b0b7230a4269479192f230aa375c40507ed11be337846e886701cc37542c78a8a1722160ca07058229e416342df85be10ca3c7c00d0a7201dc41c478b941e1ad45524783842e05040c2477d8d6a20823acca0f13522d5a393c2f1069628e2392c59f14711c8e1098a2a8e2726ac2a387048e13280c03f82131619063e09d8b9f031d134e274860d187e304c26786c7189a31c433784d3174621aa381c6b713151a1e48387ae878f09ec1e345438e1a1f8c25443c7878e1a1c2a183950f15184e1bb84be8a87150c21386128dd7050456e469f912a1b7442d43c78a860e3c0b383c6824f1b2409388268a87282c34f86870a8512661668498825f1fdc09746e78cce232a356c6b50fe11a7e213869f150e292234fc4270c05103e251840e8aef0b3416985768d3b301c4db468d8ed61a3216ec1eb05ba07ba349cb2507911a36359898a8d0f09ec4e684270c0515de101857689330954164437d891a0df424c42fb919e0bea31bc2170c6d1a0e6038a948c772c0c42745b3941e1abc4e485b2857b07ac15e83d2823b283c35a89ac822f045c08e83d28c6f2984565463181860732317c003041107ce0f98a4e8c27059c5ae454f916a162c40442078aba153a0b8c6a30ed61cfa0b7c17102dd080e103820307a50f461e884328a33382c28c45eb92e217ac2998b048c1f154c2b587a51366212a304c6b70e7d0af603c8a8a85370a6c15e86fc866b122c50c4333866a0ccc4134605835e124c2df44bd924a249c25e460382ce2de22eec1b10366204a2e2c8950dba2222257c413095d103e20786ac8b77144c3ff8c128b231dac24e428b940a0ddc1454047808e15661698a7082df05bc1e44557871e0ff22a1ca0f119a1e2a27dcca309dd13b638c8b41041112d621784e9176630b45ce442988d6307a087ca0d021e109c50343e9941e272459543e5885228321d5ca03173a25121c6cd6911910c565cd8a03140a2ec45eb85db06132e0438784b485c3)) (q (ReplayFast.packedGroup 6 0x29f2054c7950151026e35d85888127283c35489ab0b39021e4668a0a810316e45f0406b86b6069a033c08300fe13aa027c2410561010e35785928083282c1238b3e805b2a1c0168a0b08161edc123402d8082113c21c8451094612944e68413009e15fc033802d050e269c02181d103ba01ac3e3834b0ea22f045b683d280d7013c4e6857f0d6a2052021c07700fa026c2b3402d805a013c2bf89cd0d6a2052016c45108720104016804300ce013c209844f094612945438751178201ac20987f701560fe2035c1dd16da167a016c02d0826010432d843908a2273403b807d01360f2401981a5010e0b34503404380ce013c01680410cb610e422889cd008601dc535807d01360f24209803300fa15fc35a87890ed221644bd818f0b19010e020843908a2128c25281d1008615dc503404380d600e4228843900820744021844f08822734503808103d604940a38a9d0d5a0772040c6b50ed2298c04040878d6a281c16987fa81030904104406b805a104c0d24067809e15fc4e68a90809f010c32d8a03009e010421c8451013601e456f404f809e25844ba404f9406010c32d804f1406010c0188a06809f25841e44043809e00b4502804307d6104c5c38a06809f281402183eb07da00b420980410cb6113c21c844108a2128c25289cd00d6013c01980670042129c04d83c901021fdc59781f90155020603b834b03b9019e4e684a50946114421c844f008200b4209804307da0fac03584a7025e019c03883d2809f273425284a308a210e4020802d0826281402183ed07d6013c035858b01020fac20981a5059a281a040ca07084223340d2857703a2020c03e807f07a6100409d87f110d225944b3832680e301f43e381d080d7162c501803b00d604ac1b4406b940600ec109818f07a601c403c81d115d61b3410181ff06ca21640ab8a18809f281c502804307da00b4227843900d600ec5018899094e019c027406b86d60fac1f68413008210e422084510946129409582a9054e15dc0e8807d07a604ec37a87cb14062e342538859060a032425040678b16010421c8451139a242c5d04043950e273435a8a07082609ec021405b8826006400d8b84809f0dac2cf81dd064201f41e540438186137a016c0410cb6113c21c844108a2128c2528a87139a013c021804f0f861f0430b8a0715920a1c32d844f088227342bf808107b6203c31a8379119a01ac502802d0042026c1e4804b0296205445688b3187a049c4d48a070c562cea021ca030086280c0c481430f861f0430b8a0701260f6c46a87c90db9010e5028213025e281c03f81d30f821f0c30b805b15be1f8c2c58a07050e0f6c407897507922024379837900ce101402186c905ba1aaa02dc07f083e1f8c35581e903de02cc1b1831c805b01ac50288cd009e2b24040880f0c6a0de432d83db12ea15fc3e187c10c2e281c02084390882114425184a5150e273402d84510872196c020804f140e02041ed806b140a024c4668ac9101e18d41bc89750afe1f0c3e08617050e113c2208a87139a020c03e84eb0b9217e404d884710920cfc19d83c904c203540438a0700960d241a6807d0946129455f87630e9e00b442c818d07be1d740e182c305c5021e4d587b101ae2bca02dc1d100b61dc407b873b12f61d1c3aa8c1d026a0f2402580a5010e107c08988ad116619643654087940e0a1c37986c9080a0b74620811280b71f0c3e08617050e114421c804103a2281432d8975140e142c05282170ea2307454c81350792012c07880f3004a021c16183d307be016c0c340d78dda0f9457c40d5842e2052035c04f0102203c3e187c10c2e01ac041858880d71104227804f159202044078635140e28d403388af116e23341bc83db0f861f0430b80410cb610e422884a3094a0744035809b0792010c06a841f0a161aac10b8c3d05ba30745a882c102862aa44ae882e81ab01045038451087207441ed865b089e28d4220806b01360f240218ac9101e18d41bc8975050e128c2528a870de6101436482dd0d55010e02181eb0d55024e03f8adf0771020602789cd0f861f0430b879080bf050c137835e809f01044e6805f15b6280c32d844f08721104228807f009e162c50280810082273456d8a0300fe084c058858b140a114421c8a991459020606a8c05010201fc2c58a0515be281c1dc86b50c56024a040c85d0f66035c09781251471013e22884390082273402f8adb140606240a1821300fe2a6450981d3089e128c2528a4b1012220c55683790bf62cd418c809902ba0f4c1248035019a046c503804f02a6016c3ae8a19083e0b7c16183f1119a24b442c893f1061017e4e6880d101e25bc02f87e31409019e1a582551449017e02f824900ce203c4e6896f101a1e42033c7f70082113c21c84511406084c03f81d30e4e2a64040806680bf200c3fb896312d6010432d844f08721104228819b140a017c4e6896f101e20343c8405f9406084c03f818912c22b7c54c872b12ea0f2409c8415127e00bc0848a2d00be1c9a11cc9610771066e4b7880f101a27343f141898426290a084ca0315360422020c041140d04262b080d080bf049442e404180be010435789cd048e07d45054093873a023c04b87690b6d019e2b0865b01360f4c09c8b6480bf017c227844100820c1c19f809710be0c2c3fb81090d5e) (ReplayFast.packedGroup 6 0xaac2678c3702ce2832220cbb3114a133c61b8167141902860c880a1020e28340b581670ca20ed42248bb30ed2009435b87a90881112661b8c25085e29f426787010d8e00f41b289fb09361cc21f0c4e9099d0ed60b387690ca230dc61286b7139a2cdc55186f50b162e7453e84cf176622e4380428584762b4a112c769139a052a0e0c6b7139a1cea0c9ca0d08260fd44e68c16832300945038193032106e613f8281180d064e5068283050a301a0c8ca0d084200ba0b2c00f002e301a0a5c57f182d03fe2bf8b7481cb309424b8a7d0cd61ba2017ca0d08260fe2013c0ff011603f2012c0270ce200945d8842f14fa1c04506816b184200bc20981bc815f038c055404980460074392402b94161e6c4948662804f19c40128bb1085e29f43808c21005e01242c5876d184a144c22184530d6e31c40d7821318f232bc5068c8513362f840b58c8d02ca0aac651801d000a133c64c8a110e6230dc0dd85e109fe06140c684f907c206445ce875306f2052a012c0490ce2110c22986b70056009c057802501d603946578b9b17c213a40c98671005600945068413004e06f20c9c165035e266c094416594fa31c40d78c79190a1cac64681b9044900ae3388011001a00cc503802b12ea2832024ca0d184a2ecc2178a7d0e020594338816b009230dc26786c706ca27ec39881c1026101260b28a05009219c20b2c671141a0a045d9842f14fa30943808671089222942678c3702ca0ed41fb819300662162338cc07074a2832335c6710cd630dc625871c8e6331c40d78c79195e32146468be117ce328a395cc85184a144c53e8c71055631e42678c8d186e1c9c65141bd837a07040c2472799320d6c0dd89148e3b30fc60946638cc6282a380c1af195e2e5237ac42f09d22ecc2ba8b9c8de70e541cd8a228c3b2614466861c84ef008c00e82768943286449684a08ddf2f4450146ed903e282a366cb9b130d1b2e6488ca68d932ff45f3449d940a1dd424e46bb93062e62356c7610e810c7e176847903b9083e1f2820e852f0a5c18f46a58ff2294234dc69b141914c63bd85308d37109c13d83ca84ef167c120827686eb0dd450c4693891e2ba22f4c5e9141d12c65028947097a12c2342c25b127918764da8493104502fe05f80c5031514c63a585308a971d8c209805b181a0f4a23ec3e5084e24643d289790ddd08fe50285530ed608fa134c3d5139e152c382423f8b3a22d4134823e883711f420d42af8c3a0aba341c3e515a916261e786dd0b110ab616682ac8bb301fc23c81528b9728142ec88b10b95198e4168aab1061196e4428ad11105191e3b683e6829f05040a745698b3e0772298c5310ad1166623985988233046403d80cc89030da401d84808c672c7c506461988e61344123892d0781184e1f283208c0b09ec5a643ff87360ffa301c41304f62e1a0cac413032a2162156c241055916163fb858486db27342c5898a83370db40cd45fb85da167c1a345f9847a2e922ccc48f0b3117ae3b48b088bd3123c33145e7879e050c0a083d911a2282a127c701049e1bea2abca0d0812155a2e7ca0f119a2ca22e4c4ff0d0a158a185c7e90d2a0c2a2ddc54b10a6212a2dcca0d10261a6a2dbc1af0de916765028553116a1dac2c585ca8b27059c0984591936a18ac51f43ff88260ffa2c4cae501510ffe13d83fe8b0f26cc2c04259891e0bb412c455b85da173a095c413007604aa291c6b70a4514d633f8da28a47115c410450b92aa0f6227bc9b5091e2b52279c7690d8513b62d682650bcd13ae2f28a0e866b121c19a44d9952a283a266c033153512be0ec81c9020e178450242ff872a0e3c50589830fee0bfa253c3cf0a02268224cc02d0e61070e0ba81c288df133462481e1092e309452e8c4a88b311bc269427182ea1f2202fc27100bd114654785b881032a3c040444f8d06283a220c55b141d10e60d9878e88531d443c140a9919e02a220ac499140d10363098a06880b181450743eb8852283a1eec59114090f3632685348797180c50643bd84f612ba1dac4131419011e0238a06843b0db410e43018ee60c021b0c361141d0ebe1ee8a0a8013253c004408f85ea023a04dc80f013501b60368a0c84e709cc380408585ee02121d6c71d09d90e761428b2484171fcc105417782ee1e4a1c1c5bb14f901f603e81dc86cb007400c81a686c7008c00f81a686bf00ec482434b84820d2c18f4057877a015c0c5433b928e0f543d28a22864f282c0a08326858f148c163432788321362190ca0d0d3629641fe4319941623344c289588617253442b42e38c1a28340598c3f186e109c30142df8d6e26d44b3845885bb253426b42c38efa283a154ca0716320984164426f931a264c50d42458bd6280a11fc4f107a908d611a8b6883f3104c01d8369020609ec54d8ad3047625d20f7ca0b08fe282c11f83cc8387189c3e488e9123d066e20888a8831f281428085870f0d057635789851045015e02b8a1682af091c323415384760c6209ec3af027a0eb451c8abb146d034e07f80d2824f287c1ea41258826069208ec73915721cd208dc07d069e0c72089c0b10afe1c6a084ca0f1392200c08e8ad714d1023e03a808e81ef102455e40f38a3e15dc078c07d03a1035e24184791045035600b80110a7e124c19d40c98ee21ad455140c38ae62dd2059cc130ffe))))) (q (q (q (ReplayFast.packedGroup 6 0x1dac4a444379406227c321443585420aec3d043e988f206e4016839b08c90f9e03f8a9882af0da40ab415386d2054a1efc6b7180e00043c842e1941e11d4170423d9416005411e8a00878726cc5bd43bb8afe2c2a1c9c39313750ece50785b315b20fa21d0c903074107de50e85b083cf07dc0f3856287070eec1d9838b078621943f3435f85da1a4a1aaca0d04f6275a192cd4f140e1f7c463401d803a09542fd42c383520d5211cc475080905363b689c7135e05320b9c41f0dd505364a78570828f04ec2db40fd86d21762013c0270ea23092064c5e50c2903061ca8326810b1f0c2bd4027810a283c4e48a0d0ea20e0c042849701fa10bc5d88a0706ee283c2748b9b0b2e16a42d2821700a2059c21380ef0e8a03040a3864f0192009c209835f0271051e507859b014a20343c540fd986e30fc6098c4b05b2283c2748b9b0b2e16a43aa80fd1896312434c8a0f101a221c44188af064a180416140fd885e2ec42748b9b0b4a16a42cb80c112f21ad426f40c1901e1afc2c185c3110d029630b87e2804f10bc5d8837700a2009c2748b9b04aa244c05280fd018230042b040ef940e096c220402789d22e6c21780271761031e09c80d8810b05341c184970ea20f9c61b8c3f18260214503409992ea0fda042c3e7010a09ec5064085885e2ec46258c490352283407783e5084a031c00082f7074a035412d80850eea18ac2178bb1141a0d941b18b4506ee0f7c62484e91736085c3a5842d16060d4c0a38a6f034e11c4208807901321bc40b981cc81df10bc5d88b4506c60d9411c8377141a0bdc1d2825b010a0c8441384a3094a03bc5378342847310bc5d88a0d09d22e6c21a83a7047110d62178bb1141a13a45cd896112ea00ba1a9c34306a621721efc4a314de10b41a1885d16060d4e04b89b50df5031e506842509d22e6c2178bb1073a2d1406384e9173610bc5d883a70471031e23384a308920fb41ef81a70e96095411c8c07120a031c56f846b086a10dc50c835310b9119e2748b9b085e2ec45068767047111262178bb1011613a45cd839d094612941aa874b05da08e46038079067e10d456f44418506209a1f3c193140d0ed600e87ac829b0f9c400838309d22e6c2d285a90b2e0ed445a814d10020e0c2748b9b10fe11020a6c88512f213a45cd876d116a165c2d08aa30aa605342e844418b4e165c3a5872f0e5a129c07a844108f2283c4e484de8883266c03f86370c4a179a1f3c38309d22e6c2d48597116a221c31a872d141a266c50781af07450ed645a88050a821cb444343ab986e1ffc38e42ab8f723062129ca030afe1bba11bc80708f206e2112c9cd110d06e622f8a870b7d064e506869b150e01b205fc13b017e0752014c02900aa061a03ec59f00fa0f4a0c8c56f0f99011e13d804682cb1d1c3aa8a1a825303540da406f919a010a01ec2f5126900964618d4f1aad00166128025007a28145d8842f14fa144c380816518421db40378c71035e06cc63c8caf190a32345f082ab1946133c5088907186e1ebc4c38b9d0ae628340b38237003a0014398877b09fe257c1f385c706f2025c0c8843f089a04a20c8c253140d028638683b5143501be01e8bb1085e29f43808025184a01bc012806d140d01be61b84cf096e2e740378651140a1db42b980a080df28143a58573093d00f60378bb3085e29f46128701007a066436383ab141a059c0c8803d00de2ecc2178a7d0e0230940cc86c707561da450681670afe0094050419198e206bc63c8caf190a32345f08ca3193228440dd8191184a00745fe82370d99064639881c70bde261c2c98b9a814328340dc8192807b01bc5d9842f14fa1c040508025184a30dc26786c7114a3124625836506c6278c4fd8107007a281c3b48a0d0afe1cc4112874b0c56059435b839d180e0a0c309819114160a8c29f8340854726cc15182688683167c1bb8340876b268c3d843418c56146c220809706820ed41a144418dfe164438587b30f550ed613184f6832328342058977093d01be5038a0d0d6e02842208b9d09d229f438081af133632bc5f08c8503661db40b28a03020e0094612837710260ee42c5800105ee096c22489cd087e0ed40e087e3032201bc2a681a70dfe1b1c36784cf18e230dc63c823715d911264cd8a0d0772096c17b881306ee18ac61285130c260c84213841f084a30dc26786c70556312462589fb168a25243d5844900de119c2e08590846f084c5de80350e4d012611b8048888306cc0d887750d6e11044e68aa3141a30b46578be10ca211340128a0700da17740d78025184a125c61b8c3f0556133c26a8685180d110601281af09f211043ba85730e96182227cccaf17c2283427c86131026281a27cc775141a13e435b87a9184a125c2dc89b5172e05ac2f08c37187e281c15585dd09aa133a2f0c253140d16e650687750c561bec2e0846702ce094c50344f9984a194427c8b9b09d2144c15584cf186e094c50344f9941a18ac5038239073a00044bc86ab147626d45cb44498116204c1ce83b90a7e112412d89b506860cbc1aa8411171511261e4853f17b511062b98775004a194450685670325094e50684270b7103561bb809504b603520c8c25316d2051c42e40a1832230940508b9b09d229f4380844101422e6c27486b70322280c3288caf17c23094289860b035e) (q (ReplayFast.packedGroup 6 0x27240fa465b8fba1d22329cbb70b8d192612384731575190e1ac860c87972fec6184399884e0f2a129c03b007e094a09bc399026d118e507848f0736118a0aeca0f119a0572320c80f11a90e8e0d783a28c6f159c07242398472283a31ac3c912ea1c8a04dc09b141d030e061876d173a23e461284e88c631fdc4be4623871e0e6c5f58a0a8c2f1b8c35884c88c1b1f7c1b746018ffe2fec3ff8caf16921802304c6c516e118066388578853f0a7c3324393848e0ac2009c3950eb1003e5068013001e05a41c942c39892312c5a282c3034d16e62c88c710f7111566a185b88687014c22a427182f205d44aa8270867b0cf453f834289330bb41c784990c7d17ee50588cf0f7d14c62988a028bf31da406743b79356188a14fc3b7053d0bbe1778b6e87a31dac59c40cb819618c20cec19d07a1065e0b38413032d17863ef8a06875715cc3b6899083db13a41d58c2481e307b407845ab986e1782174cd4f1aa503de20480f7034a0dac2d54243859a090a165c76d0c8a0ba202cc059059517ce50382cf06e20b22214c40b085113a62748c13175e297c1f04491936a124449045ef82262dca2f3c489091a293a2bccc3116e216dc293c6c5039513f65028bb10bb62a5a26cc199182512ce0cc8bf888cf283c247845d0ed21c0a22ac0510ce50fee3a886c287e31b7428243e9891e0984529425d805e09744ba43bf90a21a2c27e439f8c9e0efa1c5c2ed091e301c1f44321941e123c22e42a38ed20c844e68a0d119e23441b98911121e0a8c1f8816713222c0c32883bf0ce62814029840c85470a8c1ca8a0d140e09ec017432185460e541908a0d04f6281a1c3ca0710261dfc1e443858c9e21ca1a8c64907750d0638c8640854728342108a06847b15e458341cb990a2fe2072ca0d08261152067c1130d6a1cd2059c9c507160e1c1c2839f0caa01ba04dcc07043101ce059809b139a283c5038a0d0bce30dc5a48c25092e30fc03985e118262ebc5d98bb11892312c1b2836313c627ec1f0839d173a009c3b68a0d04f6275c351862b093603942338b4d07620e9c50582a30a720d02039cb49184a125c05989cd0136283c5038a0d04f6179c61b800b154e0b8c69e8caf0a8216cc3518855096630640d78b9100e6033c1ca838f074e08f432881cb0aa908f624f849b0db61b843678b9d105e0f844948bfb117e12bc2898bb317620fec1a840cf941e06bc506841307ea1d9c0b5852680e732bc1098b49184a125c2a0809b141e06bc0598a0d140e0b8c69e89cd141608f41d8838f0ca225d426c88e1093601cc03180ce86a30e741a845e7940e02cc4e6869a885f10bc6098baf14be14b22f0c509187e2ebc1d58c250a5917662898bfb0ffe3092155c879055515062d285a710aa16442a0447d884211f20e1c1ab038505b6284816c8b8f35ac5e745c39ad62322012ca210049170648d80248b73246c6ac44ef994a13ba2dbcca517c111be2378c7c8b6711bc63f400b88de002a0f0c1e118f9169e0f08c7e8b4b07840054599930e1ef22cbc9870f99144e4c38c7a89d313a4289445989d21832217c42f0a250d4e4f283528133026450643938726283211bc237141d1146228845884e306ac138459393922c820b9c17314190ec61d88a0c82bb0574507458584f217e22c1c2ed0b31034e0698a028ae326543304219925e283a0cdc219033515362c28a0e8a47207450743838be60e0a0dcca0f092606dc17c81b883ef07dc50144cf8372283a11ec011047909de12a8276896f15343598582855f234415744b5872a148a17dc7ef05f502ce059809b141e064c50340b38b262e74274860d03c230dc61f80b30ae232bc25986a318322ad425a8c25099e12dc38440a98f82200405445938afe1d2c35188148adf32bc60c4093919a024a04dc6af0136272455a409b813629f427484c51739026e5068c25092e078465782e31a7a15c42598c19096a164c4e480b10ade1da4109841300761abc3bb89910e7614d40a7843d0dc21b7c04d80a510ee1f6c36c4593898a1c6a2b7cc25140a2ecc0838987098a2e72155c8550555150660c84b285570aac2594509885e183218bc36904820c5a25acc7f18f62e42171ca070ade32bc2848593001615c42a0885518fa31c42cb82e3139212d2171ca7d141a09ec35182e3139a2ad22cbc597141e1a8c3b58a0d04f62d246128a7d01ca00ec0c98413092e1ba421784b5186e30fc3288bb1139a304c36083b1120a312c4fd89e314160d4433482a28b2f2ecc2178b4914f9164e0f0846f092e183461b8c25085e13a45d98b9d0c0e064c5074591990a1c3c365435181aa0d421fdc55313662d1a121c24307f515ee0f08571801631fc42a42eb85d61a1206cc56101b115be2b78caf0a1218340f0800b10aa31fc63e8a7d169231c22b7c42f17620044007800d077228322a0cc850016223442a870f18e231f229ac64d0b290c2633783088a37050c3764505913e15fc32d40998826026221cc0130871140e32889ba89f301fc23c84d583622b7a219c015001a301c219414982162ff432985ee80af052402b43b7917a140a00ec023003905260a483b6894f06bc4f644678ca214121aec24108260d72232c73d154e1cfa14fcd7f117a14d2067ca0300760a7c067431994162614466831907aa2b0c30844498d461d0c35644418d46) (ReplayFast.packedGroup 6 0xc2433183590ca6170c39783b6844f0fdc3288625044e19cc638857900a60c541ac8a7110de0b4c32985c310ce277428388eb0d2608cc345869d170636bc58e44ab825e116c23c4489941a0e8c0978a0a876f1c641d0c4ab0b6d08b65c1869c83ef24ac5018a050aea1dd45b3877b07aa257c27f88b7074208b4348889303ed095e5028775076e1224131895f0ad60de412b46ad979a0612290cb13163a1482337c7171bc9002e304800a8cdb11bc0054609833216ca26cc4d90b6516de28b85219706027429043cb87c2072a07dc47905da03ea0e5c3cb0c12072c2db42e585ca19bc5de439393960e4a30ac9b513560d82307cd8f0cfe281c3ef873c8a13277438c87d90a11007600e8abf042e2bf2004c8b300110bee17d82068ba719b442b43679706194c1b34585990a272a24ec49d1409152650285d30a910e5e1cb82f70b09176639c8b530b8515ae2ea8c228a4f09ec01745218d3a107435643bf8ad61a441df45099afe2fd2242c67f0e710f3e58183ce88a313ec2908526883731c42ec43678b2e2c72184c4510612351424241db838e076c307421586ce085420d4175941e05d430a419988b206640f644d98b56142426c45199c0a146220ece0308391a7670185188d27382c34946999c161a621c6c38d0d39170e2e1869c8e7b0e3446547398b86234a289c51317211cc65fd8b908e5f2edc6c2466390e2281a2ecc5d90cc509a6351826886a315d41a8470188421c02361c6c3140912ce25981908bb305b42ec4477862211da395c97f133a25f22f8c9cd07750ffe4ba83fe83ab15dc079813b03a90fce4e6814a879f17c41e740ab815625d41f9455d8aba1c9e5448c268cb7280c453865a8e4b31246258b450f311276280849c82db05b40f646258ca2126a2cbcd8f0cfe277218ac3151736280c5028bb10bb6165a23ec9b3049e0f94213822713ee251c23e45f18c4a17c2354ca0f0d52208237dc38314351b7e36f8a0e8d532b5c3f545f98b3617e22ffc4ab170503260648a0e891318ac4d584cb09122aca049ca0f130a024a244c6a90911165637d8a0c8a63140c24f41278a62049a134c9b30c561da413444ab9b1e19fc25545298ca22a8a244c62b0eea1652234c4690912133a0a5c7690295147650185290bfd082e105851c8e4702142bf84c5035706ac3fa8afa898b2c0c26247198cfe2ffa180c94f06011c4e38c89fc8e1b31c450c8201168a21b20b2c94d02c91c2e50288b513711c061f28baa8deb280c2b9875116a91ba608582ea88970f3c581862504e50d463468350841b15dc0e841ef841a293a03ec2ed00f903ee5f4807c818328340608a0f1416050423a80fa818307bc501832708960302370c5770591159635a87690ac903062bf80c10e0114763b4850507e21b8c370418b842e1d440c5403985a600e2174cc7108b207840f687b9190a31e46468c37184a0f8428e8d4f092a15e46a18d530dd20ba22bec17502c615f43e946b98f4e288a30ac1790d7218522fcc6f5079d15262a485cc83df283450385f9141607bc507838f0762003c0b584168bf328345038a0b0e160e3c28189c90bf11c2e501857f0e160e54380470b9392282c5018a070afe2a444dd470193921ad43b4878b11ee1cd432685e48dff1adc0d7884e8df725d436046f58f4e0eda288c6430a211bbe6a7849487272ef45b8403980720e4a27ecb9b09fa280a2bccc7103da31e461b8c2507c215e2374c5e1176d1b266388b9b03da31e46428c8d186e1ba450144ef98e22e6c0f68c79191a11640f087b9140613ec27786c90321149e27d852709dd1bae33f8a8c8db319144994429806610a218ac6d906291ba62bc8a9716e21b261a786c8862b30dc18a43bb8c8a0eea370c64d1545147627d835b0a391b7e466878a8a3b13ec27789e7175a2fe218ac3150a3a2e0236cc9e71701198e2bc86d90cc628bc17546db807a159a36cc6090af332146468b710a4215e20f6c45903d91b3601d8b0e8c63262435489ab0c611b1e1698a448d8722d459c460f916a1fb430746c1939a26ea0ccc1990e391ab6345823282db06640b6409d813a23ba355cd991b511a766cb88d88b4b169442a400b8016215234cce330f69055671981548d2738d43da441d9c6a1072345ce3502a9199e4e48a0e838705e40e14623872a188a20bc69d141d0efe42683be80270e3c0094237900608da10ec4a304390e8e1d18a0e847b1fe411e419d882e06722ccca5714190bae289859884f309e417546438ca2265a2fac643140d144e274851282db05b460944198cce234a1c9c4190725013e166804e826f04dc5054595939e1c4a262c9790b2905760ae8399140d05764e68a0d0bea00b4262815d141626ac3578b2b115515c64e18570843b104410e45f5940e064c50744c5940e280c2628193141d07ce0f9851e8b8f22bc44888848a63280c2b981c90a610ba617485c6869f2f242fa8bc6811b02341a7833e8d0b0a94505455b85e2156a240cc8d0a2612045fd467199361c6464c42e580460084172466f8032006c172415d941e26ac0ae4571913a15c2335c2ed0b3e0cfa08cc11914050e66506827b07310f461e88a0489030d8c3d742a580760da4123848114ea0a92334c80b077119963f68c328cc730c430444d9987e1362298c1d90a61198604783b887330e6450641f58d5e))) (q (q (ReplayFast.packedGroup 6 0x6bc3b483fb03662834048875f00660f5c1d289750362159c04c845308860e5450384130c56043c183833f012e08f4057885d0c5a0ad40d28177009902be01481af0d6e281c04881b3140615fc3b483fb141a06c42b383a5173630dc30481ed0b72002c6578c190a1a00140128d4f06b2183c3af8033082625d40de8c7106aa37c43ef8071184a321450587171bc60c5443786530b2e141c475869304661a2c34e8b831b5e2c7204fcd7f0c1e17d42cb850711d61a4c119868b0d3a2e0c6d78b1c812300a45038a0d036206cc2b380e504f101c635b8457139226441fa404d87b225e401ec1430d5900a65068029012211e404f803d140e1d1413d842704b602bc0388361065a0c7c026807702de0fda057ca030b261182038c593140500f604f809105da11e40148a0d032e059c0ae8071140e1d1413d837700a20ef412a80fb0cbe0e9c489819505320a4c019803d04cd027e04886150cfe0bb423c8d7f0052282c38b8de31b1e28345cd8a03186e07b431586090016027c2c987690c8a0e8c2318461190a16e46f88395140e353c3ef8daf195e126c1dd8c1918e2270c4e3850d064a272c3738b1311d61a4c119868b0d3a2e0c58e89dd0bea0dbc5b886c9092a326464d89e7176634f438f8bed01ba10da04fcb9b186e002c304862b03da024430a867f05da35fc0148a0b0e2e378c6c78a0d1406309410a83e10afe281c6a787df04f602fc1ca839b1be236bc04f83a306c22d2c64285b9091602bc1f2841f1676132c088892d125609dc5f184db17be13ec28683250dce2c4c475869304661a2c34e8b83163a27742fa836f187612545fc87fd1a7a31c45d9889f024d02be505802905da18545038a0d04f602fc04f8413015e07da06ec94d0bad02be32883f6813f28341cd827b0ed2280c2bf84130c561ad44e484451322027c1fb82630d0502465068a07078e02bc501889914162834315847905da18542bf812f0ea21da432283a308c611840f7839501220f945598533049a2c12048ca0700520bb45068479141602bc0978461074a0e9c6d7839508c637c45cd81ed186e18241d185b9190a280c3a8857f0c2a002c315837704f61f7c6a788990e2e378c20a816d177a32bc5a483bb183231c44e189c70a1a0c944e5824516e20afc55483590c1e0e1c5898091087223ac07380dd0d262ecc5e3823303221a2c5c0869d10de0d9a0f7ca0309ca2c5c2d640af8052281c1bb8a0d04f6282c097847905da0d8410a8b4b091602bc32f815d03de0752057ca0700520bb45068a0b025e11e4230839508c60d841d18615140615fc209837704f618ac3b4820d0ca2193c326864307ee02bc18387bb0e6629dc415420d941a00a43b4862b141604bc23c8461072a0d8424582ed08c608541d18615140e0ddc13d81f707ca043c1a185810626178c351820c83ef282c0148a0d05da11e42318461186e281c1d28daf072a37c41b0848b1736309427484590b4e0e8c2dc8c85042a18542bd837704f61f7c6a787171bc6280c20a816d01322ef4657849b012201dc60c857918e210e40e8850d064a0d64307857716260b1453888eb1552039c06e869312522ecc5e3823317c60c24331868b0ca61cbc34e85970bfd05b650380450ab100a6014869b140d01365068a07084e09ec176831f00ee1d7c0268a7105220a5a014cb9b08b2280c50285db176205b42bd85a714161c5c6f18a0d186e13f41138d7f00521ffc6a7873103ee0e6c6f88257005228143038a0284af32bc3008c1906b217d428688c50c1e165c28388eb0d2608cc345869d170636bc58e41f7940a00a450182ed08f2181c22d4029844e19fc17684791afe28145cd84591406176c5d8816d0af6169c5058d8f141a309420982150a26281c13d80bf072a0e941cd8d4f03ee2834503827b017e0e6c10a8413140a1dd450185750d6a272448583ab019e190c1fb8425005107de22f89b5091632bc60c850d064a1b9c0fb83e50c86026424d8077063e0744195832d0dc107de5cd8459140628142ed8bb102da169c2898c19141a0e8c6428df10fbe30dc27e862b14161c5c6f1891f15aa132c49681f704ee31c420d8be309b617d4184859717ea0e8205fc2ed08f21f145a6845b06be184c466856480532834503827b072a104c23c8a050eea18ac50185751356111448f8257125a02fc0ea827700fa000c01489470bc60de44a0422785da283450182270b2617a450286f50aea18ac3ba8899140e09ec4318a0b08262d241fd86b305be0e9416583e507ee02640bd817d08f22d6216fc61305be0f3a165c3950c8a18ac506839f05960edc31143cf873e078a1dbc7a3079d089e1768a0d082630945cd8a03140a176c5d8816d08b2169c24485b9190a15ec50587171bc6363c255839b1be2281c3ef827b025e32bc60c850d1a9e0c941138643093631c42bc831506b221bc32985c30b2e141c475869304661a2c34e8b831b5e2c72113cb9b140628142ed8bb102da11642d384890b7232bc60c857b0a1a282c1928d4f025e2834255839b140e09ec3ef8df10826309464287750c561c5c6f18d8f044e28345058a05140618ac24484ab072a0e6c5038b9b0bb62ec40b684590b4e16e46578c190af614341928d4f025e1f7c6f88c25190a30dc38b8de31b1e043c1b08241136a295448f84cb03ee136c5f18c710af2) (ReplayFast.packedGroup 6 0x104c01d87690d46052c4c8821f15360d7403d80cd022a01a419a866a80eb281c08889cd141a09ec03a8651169a0e941d3837e80eb283403a411182961c22086c6a31392044c0168631132214f203acb49140e1da43518465098e130403d807503f100264e38008819f272406740fb96262c744758b830d2603ea082c4c70a7503ee34e868b01db08cc4e6842a811b0ddc6248c4b06c62d1416181a90ac21f92044cd4f118d004e5068a07002609ec5698311020a283c04486b70926133a044c105141e0224502858b0eda004c503827b15a60c44450811108ca085c046803b01122814088860b06d2004c503827b15a60c4c3b68465042e033418882a500b604940828a0f021a150c4e389c3139a162c450821d116a03b40db80fb08be123408c408d892606e404681f88223281c13d8ad300260a941b4805b007604940448105141e04344e68a050eda0c442a18249141626641ca8611138e270c2c583070c720b5420986510c9e190c1fb80e3056a0ae44f288b5040e0bec3d3887504961e7425884f10922025c1a3410d940a162c3b688a1043a282c31c899906260924209803b06d20e1439d821f13222dd43a68ab1019a2a6c0c2835d00d204340a183ef0bce19ac0a688b5040e12c42fd41058112281450382a514161abc4e4861d03ea02340884089940e09ec01d812505a20b3c0098ad306260c1c188823b06d20e74260813f141e023c10e81b5164e03ec25286cd020a02241108211024d04fe4e485ee825f159c5694013941a0e8c50382a5141609ec56980130d5e272430e808d022228143c2830509822dcc089412186de2fd424287190a41046613d803b024a0b44090859c81db085c0ae8a050eda09ec01d812505aa2b4c11d8249054a282c209836912ea02640fc8ab107ca0fbc08c80ed096217343d284ad106e1bca093c413020607cc173401386d2281c13d83a30d5e27240fa88031416091c204801308f61de2088c58b0eda09ec1b486af1392267c3d48b730ca2085c01d805b06ba2b4a080c3e5068503ee2348a0e8123024450640ed978619dc2618bc4817f2dc43748b71039602fc17540e1820200dc169830e81bb1a2433d40579416102c0a08057075102fe2578bac813b02744f18bde81430c0435186a70dba171c264864f085a11244a680a0815f22bc258409f8eea111a04ecbb1085e12045024091871e18ca014c029141e280c4e480c10d6a1da436f8aa30c9a193c2f2407185ca2e02026ca0f1392173a01fc69d0a3219bc4ff4029807e28340148a8700da281a01fca03141a00a42bf8daf195e00b425184a5150e27346c78b9b186e07b4304800b009a35fc33f83a3190a16e42f883f30c5630646128c710182281c2bc850d08261c5c3ef8279004a1b9c038832108ba02446f889b51bc605046a786190bea277458e851711d61a4c215868b0d3a143c5468d9317ea28244378d3d062a138444f8085147600fc4aa8b3a812301346bf8d8f0cfe2e6c0f68c370c122834014802d074616e40058caf1832143450185f107e615e401286e71b5e2c4c0608717150e27341908df111d6353c2fa89dd163a2e0c20e842b0d3a1a2a038c76905da11e435b8c07166e25ec266803310b206140df831f0e9e15a2026ca03005227341dd8a03141a00a42bf89cd009a1da4503839700e21adc0e08c07166e10a2038ca0d0052280c1f989cd140e013444c857f005a128c2528a8700e2024401f810f048d02465068029150e00b40268a0307e6281c06080911be227346a78caf173630dc30481ed18e21ee460c80710af20d6464282ab064a1f7c38b8c251b5e363c50283150d4a21bc39186530ede0e343978d930d562c7428b88eb0d2610ac345869d0dd6143a01fc377141a09ec0a084750826157c57c816d082a05a40b58b010a7e0d5c4f78af107d616fc2bb808307a60b240ce813f018a07f41968ba9030600fc14e86f70b6102461cb8a0d05c2108417c89750abd01c6506802d150e08e4176404d941a104c50180290afe2a1c4e68a0b009a1adc0d9844d036206bc21f8567140e1da459b8ac515460fe432683cd021e25cc13c8307180e0cfc1a28033012e098c15a823d03f60692026ca0b0e2e378c61b8b9b0c1207b450680291b5e32bc01689cd1b1e280c1f98c71140e1ee415587df1832353c192804d0af20d640388091140600a45068a0706ee09ec3158769082615fc01684a3094a2a1c4e6848f04c210845af840d07d217cc164878115f205a4133857715062c0433e853f052a0a4c14780ed01c20fac1548403033e08aa048cdf10cfe183c58988eb0d2610ac345869d17062c744ee82e90ca634f443784e10d4a1c8a038c029141628344e68d4f195e2e6c61b860903da280c1f98c710f723064026857906b232141558325140e1f7c38b8de3184a36bc0168a871b1e281418a86a510de1c8c329876f071a1cbc5898d930d562c7404e869308561a2c34e8b831be20c82026ca0d005200b41d14029941a00a41c78a07072e09ec02681b301c9013650680290c56281c13d82190b0618545068409071e050430983270c32233448f402980520e645034029940600a42bf81af195e28340d881b30ace1adc50587171bc62e6c61b81ed0ed2182400585b907f63064002850d082600940388a071a9e0d541ac8df1013e280c014857f0d6e)) (q (ReplayFast.packedGroup 6 0x29c4e487690d6a015c3288735158a163c2cd4057814e0e5450689c90ed21ad400f89ab018600b456280bb017e030446d88dd04260dcc4c580568187029c3b486b5072a272446d88dd119a0dcc50585030e6902fe46a880f0d5102ee241847f0fd6190450540a7941a27243b486b51356035c05d80a700fe27244d586b501ae084c09d8b3d039a08143d840bb940600a4005857f0b2609ec4018b57005a25ec2948413174212d41fa40a793921ad44d580130a462b14411880d101e179437289790635028e05380a30399021e23f808701ad028605d80a0816734f43ef82e3118d02be59b802e80d707843dc86cb00d61c72052c36904820d2c35d855a814303140e6409f9762281463881cb16e22a5c3388686813b191432881308137104c01d81828127309405f40818b0a2dc2037c4750865010e021803880d300a44d98c41140a266c50185730056030445a8043093a251c4aa86b91605002e0058a06806b0dbc5fa80348017280c0a58029001606b40ec81c904d1010e0148a03140a1db4385402b8052280c50285730c8d002e5538a0300de002c29b874b113208a401589cd06aa2834209827b0052024c553806f001627244e6802b141a010c040802b154e01bc0058a0d139a27240218a030a6e1d2c44c8229133200a43f68253082609ec09282d50f3a2d240348395074a18443808099049206dc153830d0aa9024e13589b309362e2c01c4081940614dc3a5889904522664014865b07021992037caa714061d2c01589cd141a282c1c78530801735fc4e48a030e9600ac4e68029195e002c5538a03005222d43b6806f09fe17542a985d080df283401589cd00520d5413d8413128e01bc5c586430c562b1a037caa714061d2c0b8400b976602044fd834f1692309404986510c9e0ec46f18daf0016227c03740938936280a040c02b139a0d54506841304f600a44a380811716190c3158ac68103126c501400b9736064c61b860903da2a5c398800b1832143404080250e2e0d546f887df1a7a11540908d4f141101be273851d0221010e1c7809280730cec014402b941e1abc4e480ff1405004e50680a1007227244e68a0700260e3c360839102d6026a009c013005600e455389c3138e010c50284410c561da4351806f136a1ec404f8707014a0272050ca0b071e0c9a04ec6d70d9e1b4c24f882f119e25e2037c039139a2d244e4803b08260d844e8816b0379010e503839d007227244e689d104f601ec02183a5088619a2021c03b0d4609e430283b90272126c082403985da05740158b490ed21a8c009806f140a162c5b08815043e26443a680af002600ac351815d00de28142c588150e9a2d8417680390142055a01ccde300561a8c0ae8ac500de28145b080430e2e162c40a874d1692309424b8caf0186150461b85b30b223064387814b173a32141f0809d16e200943b48991140e00e433f8d8f002636bc0508d7f1a9e0d6430680ab1be20e6c2108526815f282c1c784730142015c1b48648814b2814057865680df052c3844043919a26ac2f28042807328340158b77140a281c1ce8c41014a004c0378a0b071e194432686dd0c9e2b9436086a30ed22ee444588950071029601587690d4618ac13986cf08c901be3b486a30c5609cc6208515001209ac2b886390152044425486dd12f20dcc26e82690f4a20ec25c4035890a1c6407d402b941a1a8c01a8a05140e00ac1c7847300de0bb4202402b80560e8a049c9bb02d6024a037c38f0eda00b428187a88057282c31c80130ae200d4502858b1392261446683850eca179403780b3101222bc32a8657126e0c2c1d7802b06321e5429280a4806b00d435783a2806b281c1ce8377012a124c04782ed0ebe033408a849302321914503821d073a023c3af82ed0f0a0d341a4865102520354330812d0b3e00d43b480ff01f2162c10f8a2d01d201d40d08135031903e601a804506ee025407c828b0446088445181a10eba2ac2061c5ab01862eca08cc49305da04644e689c90c7904663b4811d022503364e480cc822b124c08a81f50745045650581af093103364e680cc822318e42c4410d90de1f7c32940399416102c239838f06d209ec12384d116fa00e409b8539027903362a1893109ea096c1818b3080d32734209827b00d20ff423b85428157277458e8b830d3a1a2c076841d11d62c4c3ef838c8127003c5c74075894a10941be404d884209ec12e401380ea283c00986af0765004e00988ab1415004e03a801305e2013203ac01305d901ce1f2809880d3283417e82f505e602aa009ca070026024c3424013940e05740098b4900d227341aa8df1141a09ec3b480cd021a34f40398caf186e01d45d884d90b2230642e08a0516ee363c612852d0b5600ec3ef870f190a0a940928ad3043a0c4433f8a0b1bc60b3c16887171a9e36bc24a873d162623ac34980ed0d161a745c18b1d0b2e194c504800516e2133c5ef8b45066901a603a8a05002628345bb858b140e09ec01d8603024a2b4c16782d100d1033669e8073195e004c0ae8c3700ea2ec426c8591183217045028b771b1e162c5038a0d04f600ec3ef8d7f054a180c0928ad30cfe1b9c5058de3059e0b4438b8069139a27241aa8df11b5e2c4c475869301da1a2c34e8b83163a165c1b78d4f092901ee50683a70ecd01a65a4821d06d2) (ReplayFast.packedGroup 6 0x14b44e5807106ca27ec5f381ab141217840c7407197f232bc03840b98052004c03f847912c2070a038cc71039628240868071031d02865038193186d0216352857f033a02142624049941a11e417685970092025461b40498026054c6428c71184a125c0f080a100922ec4217852d0f7202e2050c0290142004c10e84f905da01fc23c821318e202f400281470916309424b802903ba0da418b82c3005a1c745d8852d195e072a05ecd7f1a9e17d205cc9cb017101260098153190a00a427c82ed08f2309424b8c7112c20ee4024806b0add0286009807f08f2084c09d80a1013502560b3802900fe00ec0ca81970ad101561e385aa806f281c014801301ba28143b6858b03ae1c0c05e864504360d5c506840b028201bc09f84a3094a072423a83c7006e283406e81c903ae28142c5876d0e06071409f4037872e09ec04a803b0aee0704062858d07a6015401b83e50229075e5068a07072e004c014806f026a18d20e4c8ab00510376506801308ea00a44b08a0700fe0e440e14019940e011400c8029022a03841f280dc838b1db427189cd0c2e0db2020ca0b141a0e3c060807f08ea10241b48041048e281c13d86c70645035e19880d6838713541dc41c18812090a04ec1410139036e23c83e6817b01e456040b79036204425b40658ca6176201bc0370c56073c05b80bd01b61a240708bdd00c9036e368867b0cf21dc406d41bf88f206220deca4f0aee1f2c0e8813b181102e66388450816f02e405b41b986d622642da41b784f603cc092402789d2009c5ce415d9be2282c6f1871702b9063e329818e836b35fc33f8418835b1da422541ab995e2dc208aca0704f6045209ac213026a1d5a0d4c36900fe084c01d84f902760ab401541a58ebe0392063c03b0426004403f836909f2031a072c01501c906666bf803482bb23ac11680ec81f30914060407d92e20302011c0230769005e23c807c8023004400b80f881db03b40ae869880070e6c001846681ef03dc506409f8332027a05fc775017d00e601c80c0810f11e40438a0e8343149c506419d830206aa005c00b0d91066e00584ee8323002c2704171872a05c2021c4a3008501d61118074831f14242cb418d85ea000c49c410d821a281a0c2c2ab0649060e38980e882ef075c2c24155986e2a5c20d40ed82aa03b20b8c3e507f905be38b80c082ab0554001868a80af015c50741659356283a052c0a5141d02ae00180aa806b000c01a415d80061a4a0abc003082d054e00183a2829f000c190414d8b26283a0a5c00305c1051e00184ce827f000c10c413d8006113a09cc003080904de00183ea8267000c1b0412d80062d2a094c00308b9049e001887c8247000c59341218006118208ec00313a1046600181228223000c2364105800618fa06cc7f7141d033e4668a0e819707b42d58b9d1766009c2fb409592ea23d2001c003141900b60a9803b005704e406c401d81960f12001c00314160304109801d0ed2033a00ec6510c8a053a001c00308262724016811315221664140827f0715000e0018769019e1ad44d587b1119a18ac009801d042600ec2098a0706d2000c35a89ab005a09ec302804f0c86115c197862f03a500760018769135600b40148a0704f6104c3158c4106aa14440674003940e0444014880304f6004c0d789c902322334089802d08f203c4209807b012a000c00e83db02c6060435f8aaf0e5620544c082170ec62afc28f82410056280c3a380290012200c4e48809165a1f54456856d187a0c2a015c27d0a721d7c128401d820a04440148009100626a450189c902322334089801d0152202444f857d0b122d0c55788ad0e5620540b281c2803b044c4e4801d0222104c0168029020a09ec326864f0c8617e200ec095038a007435e88150e6e00aa04ac11104f600b42098029100604144d48a0302322334089811d0c9a193c3218bab007202542fc411d820a044c08c81110052002440189a914062724466811d0222104c0098479035e03c40148803020a26a413d8a031392046446681130d7e1af43e98603003a100449587010a3e0f4c5118c0d04c6192a08ec72b0e422054551873713020b5c0158809165a1f543e788ad0ada30f44a685d3123d025635f82c6805704440098105022604640d7847901e200a40048803135209ec50189c9119a152c1b58133115a30f432c8a22803b004c0888105022604640d789c9140600a440187d30c0626a4466802b092602541bb801c822309ec08e8111005a09ec20982ff12ed04760098111042606bc0e981e9005a066c03f865102e6104c18f8b7f07ed03ee1b480fa82232724089811081f7084c07d40fd835e0b4c16680fc816f02dc0e741198232282c0168a0704f6024208cc49314160e3c01684a705ee0be44ba41158a3e29c2088c6b50ed21cd2082ca07005a0d52009c013001503fe5018b93005103f60f58213028e0af207dc0f10a95010e2088a328057280c2bf80c10056010a023c569140e109c02340f98a7203f206ac47108d60352074c62b0eea151c37e40d788f20bb418e40d586e20dd2066c61f0daa1bf2061c6b709e502fe45a84ff0aa6174200ac9c9140e283c00880150ebe09e2049cc37184a14b42d58c710af21b1404940bb940a154c05d818f0bf902ee5028553031e18ea053c947142a0f54310834080af)))) (q (q (ReplayFast.packedGroup 6 0x4345048d3d0006004c6428caf0036309400c8a0d0002281c00a80b9176210bc0c98c370a5a009c0208d4f18e2125c0f087b918320d643ef8d8f0e2e36bc33f82ab004a37c401489cd001e378c0558653141234f4086807f08f20da4011803b082609ec50284f9043a0bb44e389c3042600340d9818d02ae036c30a812d09160e54079811f05620c1c02287250e1a2fe40ad842317022e7438a84db115e0ca4203400392ea000c1e48099026205cc21e8a9b072a0f5c1f28425021e047c1838295008a1c341008161025a121c5c086b703760cfc5fc84b304e2128404b8be3173a038c48e87a30e4d011e6bf86e71626057458e89dd1a9e17d2022c371022e0e22013cc71139606ac0e58c9919360d944fd83ac801f004c007806f0c69006e3b4801a803b01d4642401b8c8a283400080150052004c1098001139a2834013813f003a281c020847902a604cc0e980db043a06fc05c8121136a122c0a1817f140a0e540db893f0b92006a01bc27b139a0e740d2402780022a9c35b876907f6030c5038a0d0c5619142ee81b3003a2734384865d002a281403986d0803b064c5034019800227342478a0d0736044417b82f907fe281a001ca0d026a18da000c0030002283450384210c560e6c3b48029003228141bb839d04f62be4014821308420984247839b026a09ec036853f0cfa0aa409d809a80330004506848f07361da42c58019000228345038421073619440d040198e6a1adc09440038002283400180b1140e162c50283770afe0004506842104c2123c1cd8029002611e403f82ed029e09642ee8213003215845b5805901a10066051801c8003281c0098c71008e30dc23780371bc636bc00c8b13004e19143ff8769141a00a465783bb01962e743dc8c1902ba2c740228041004e18a40288373000202e45064051804e1914023862b0ed2283457f8050808b28142c5821b0bee1c0c6a7847900fe054c176859701b6073c64281471396122c04f85f51afe087432e817f0ac606dc280804480a30ddc05c865d0506096c33e404982c606042c785ea808f28342138049141a004c01383c705da00a403f84790c8a1da42c5821b0e062a640234049940a0ddc02880ef017100660c98d8f003235fc33f86e705da28340a98027006e00a4024801300fe11e4322862b0ed22834020858b0436172438181cf1a9e074c0a38143016626d449f84e31476255400d4049976616ac038401b8976060c05340198032009c50683c70052006c02086290b16353c05984e301c61a3434f401b9766015400d4019804e28341e380410c8a18ac3b48029002601245d98bb10b16086c2e483770e06103c13d801908f201fc0a982ed06d2074c06d81470046080c104859f07a615844da848b01d2022c0ff8577128e0cf45398aa9083e233c538835101ce034a024c027141a19143b48029009201ac03280491a7a283402a827b0fbe004c6388027078e30dc23787b90c8a18ac3b480291b1e02146c783e51a9e05b4433873d092a32bc60c408595ce19ec38886890e7a03845f38153190a272c27d86ee80d728142c5821b0e0601aa038c01318e230dc2378caf0309006e0098c71186e11bc65781848033006c00c406b84f6004c014840f08f201fc176836903a6073c0a3802300b6080c0bf8125091606f2032c0491a7a283402a87df002631c401383c7186e11bc3dc86450c561da458b8d4f179232bc1dd8c19173a12540aa8a0900c901260138041127e1e7c3228769006e00a4009847900fe044c3818b010092073c408851a80932934022c0410c52038c44a864511061f042f54027806e378c6d780451626281c0148a0d026a009c4b0839d07721d7c13c40278fbe01240148d8f140a2ec4035847900fe19fc1b4873d0046064c5068055002631c40a98c851396353c0148213184a30dc0138359092a00140d58d3d01b6279c1ad8085023e2eb45ce84d280d7004c6388c25092e07845068bb100aa1ee43ef85a50326353c013850d118d01266128497002631c40f085a5141a00a46c78d7f08f201fc0a982ed0cfe3214373801106d20c5c04a80b90236069c61b8bb10e3a01ac29689cb08a2143419240459b5e011458e803702b901165038049008a064c0134045940e00a450680711a7a04d40c98045005201c401d8a0d0826010469e8a0700921e7c01b80a10ca2193c326843d09921f5436e86ed016d02862c580711a7a281c05087c31a7a1f042f540a1808200a42c580a10092225418081930f3e004c315803710b6171c26487f50ff203d40ef842d0fba296c4a687e30bee1adc16c826f0dda050c0df4045940a25841ce8267052a0112013c01318e2309424b81e1141a031401480bd0b16004c6388c25092e07843b48a0d195e30643dc80cb004e1944327873b160609ec09a800106fd03165d880550f7232bc60c40bd802631c4612849703c228345d980550f7232bc60c409b833e026a022ca0d0052258409a83b904b60ddc13d862b0ed202f4506802912c204d41dc825b00020e74133875f0a7e0ddc01d841304f6103c10987690ca2193c3028af9030e2a6c58182c1094a0f9420f835300a6011453781a30ce902f6160810105890286358853480e3353c0508a070052283424a8071176225841ce80b90ebe09e2038ca0d0026054c6428597009230946c78c7100aa) (q (ReplayFast.packedGroup 6 0x5540498bc702161ffc05a810302ee027a019c31f08f20cc40a34023940e32bc01180df01d6039c0198a0d140e09ec5f48039141a000400980c7006e276a01ccb9d004a000445a8a0d002631c4063803703b6221c26d8043010100ce503802301ce03ac6578a0d04f62fa45cd8025141a003c0098c7102a6180c6428392804b064c0f64023995e004c5d8802314062e6c2ed819302a9008e3b68a0d0026003c2078033139a129423c8023004900ce3b68bb1195e2834000801318e200cc02a862b13661b0c0ed86ff148e2dc44e58c85003500ce1b4807f000218ac4d986ff01ae04ca012c27b042600ec0ea812480471c0c002401b941a003c13d801308f203ea00cc5770589005650288b50a91003e00c811300820004054800f0d6e06bc620801a801f281c00a8279001d006e562803e801f283400980190002003c1f184f914060fc40a98c40801f2834000801b0792003c23c8539028e01dc19881dc8037010450683d700320004054801b0b12054c620401b822605e401f40158032044c5068041002a00040548009072a2a1c1d283a70046006c2b3809907ca00cc3138ac70072020c03f8a03113e14143eb80248073004c089804108f2017c3588270806700040208a0d00361d7c1eb858902a63102012c5bd177e16c200dca0d001e0004543818d00ee11e417a833103b900660078a0d00320e9c00d8289051a1b6a00dc001139a003c23c801b05ea063403b833103b9006e5038019139a28341d2809907ca1d7c01983d712ea109c00a8001008202a44e68a0d00320e941d38023072a044c20984790ed218ac4d98b03004a00e44bc801b007a0f6201cc01315c61544041870503e20742012cc4112f2161a011ca0d0826000402086b7035e06cc62089750ace1da4315897907ee11f45034019939a283400c81b30362159c072401988f2048200ac015139a0d545034015800200540898a0d073600042828a07050e1f0c3e0842115f217aa00ac7090049003e000800f116a28140098479141a281c13d80410e12006428289cd002a02a40118c410ed218ac4bc80390626019c03b810f013100e602280010082281c00788b5140a1c2400c8505139a0d540548023188225e44d9862b0ed20854506801506f209ec01c8a0704f601041f2842506862b542bb8b148073281c00082150132063401c848b0aed01160e886b7036611f404c403986721d6a011ca0d02a5006e00981af08f22834033802303a20f5c0f2811c8033003c43d8001116a28141058708801f225400087ed001e270c0898886801f00043f688950df21f043eb87c30faa2834503827b00821e7c00c8009008a280c2bf852f044a10ec1cc801b0dc6003c0a98a0c801f31043b4862b13661b744aa847d0cf6093c157873f0aae253401c8747001e135c1c14045808a004c00087ed112a1be423c8a0d0312050c0a98046808b00045038a0d0d6e06bc0d9899b188228141ce8709006e0f7a00cc019008a00043f688950df228340a980478f821f0c0008041188218ac371850a808b0da4009807f00021fb444a86f90f821f0c23c8a0d140e09ec0a1804500021fb444a86f90f8628340a98046808b104c109803b167a1a8402781cd1882011200dc1130035006600c80010fda225437c87d70f9e1f54009847900821e7c5068a030afe14bc00483bf00ca050c035879f124e23a4118805880d701ac501857f0a5e1fb450380410f3e22541328533046217b439685b1131a238c47982db058e0dec00d826d0b8901ae02c879d131a071c34b882909da104c00a8083042e062c2d781ce80cb00040048a030afe14bc00c87ed112a1be43e187cf0faa01043cf806b00ca14cc493805880d7280c2bf87c10fae1f0c3e78895000201042de85b10e5a08bc138855d0f3a15142c4401980021fb444a86f90faa2834503827b05761a0413a82b70d1e0a840898887044a01ec0358a0d002a104c01d801910b210d40b5839502ad01ae00087ed112a044c4438a0d0df21f5c3e187d500821e7c50180650b7a1cb4394815304e5019640d852b028901661df879d0d2a1a4437d4051986e32bc0098c7102aa072c5ce852d07763092021c07504f6004c44d8895113223fc021805b14060b3416880fd0aee00ec109846b02be06e4527807904420b9c1e94047800231040114019941a004c1c7806f0031011610481ac807f25e42f54025940a22d42c5854f093a200440284c4804701043148588803b143c478803f01d9006e506827b044a275a00cca0d002a1652007c747187a2b1c416894d04dd0036000800f195e30dc0068caf0006006430083bb0c3500660098961073a1d7c2078c7104f6001409a83b90a7e08d409b8019002631c400089db03b62e745f183ca80332ecc29681cb004e0074046400f83da16ac5ce8b9b1766000c4ed400d986e004c5cd81ed07c2009c64281528007258401b4001941a054c657801318e2006c612849703c200645068001140e005405c8bb1085e1ee460c82ab0cfe00a44e6800f1bc632146c78daf032630dc2968027004a011c657801318e2006c612849703c200645068001140e005405c8bb1085e1ee460c82ab190a064c61b852d004e0094014807f08f20da4011803b082609ec3ef84f9043a19fc17689cd001e378c315821300821c5c6f88d8f1b5e353c1ac80ab0ca6) (ReplayFast.packedGroup 5 0x545068152802b003c69e8003002631c461b846f000a2e6c0f687b9195e306422a866d118217043b68017140615d45068a0704f61f7c0008daf0aa600f44d9862b1a9e1bf45048653001600544e684a3150e12944ed8d7f082611e43018bf5075a1c640e88b1d0a2e020c03b801f02ba05041ab824707821f2c10b810502b2293c07b40158006003c69e8005002631c461b866d08de2e6c0f687b9118232bc60c85c108aa000c0078d3d1a9e282400089b30aa61db431586fd140615d401e899b116a281c3ef816f008236bc1aa80151be2378c0cc87ed13b62e4c44c81db00361cb44ad815103cd007e0268a0c8037266c62089b3160625543d38a230b76251a00bc0010d6e06bc4cd4005800a1c22006ca07081a012c1c5400b8bb206d2002c961001e00145038a0d042600dc1dd81f8800b004c03c8021003e003c01d8213141a0da427c802b04fe0a12001c00d1766000c612842f0026002c61b852d002e00345d98003184a002c61b852d140a004c007870908f210bc0028a0d18e203c465781cb06c6278c0d38149048205545cd84f9011e04ba00bcc85195e009a005c193140d000e5038193141a054c0068bb3195e16ac50687ff140a002c08380510006281a006c58b0019005600089b30c561bfc506838f024d003600a800d035e281c00d401180fe0bb4019400d802a000445a8a0d001e004c0068b9d140e09ec31580170fda2004402883f002202ec37f8024802f281c506862b0002064c13d84130aa61db445a8041004600244cd89b30d6e1bf401c8a0d001e09ec009821306d62264095805b01b6005a01cc2251622221c53b89c3000625340b885cb019a2c6c11f400d801a1c6c00a85db0eda281c6578a0d0026064c2bc81550db2000c5d84025835206fa011ca0d04f60e6c210835515f2239c2d48224802b28340078001002631c45018b9b140e0054642803d195e00944e58b7117ce180a00aca0d02a50036657800d002a00043f682f1141a01fc01981530d6e266a00acb9b007100365038023002a280c2ed8b9b00c2018c00981b3195e283413d8001116a1dd431589b30826064c0aa8bb101d6039c5708009006603fc44c89db001a08944e18c2507f61d444318a7700fa05c415f403d8baa02fa01cc001141a281c13d8041002631c4012862b107a054c642899b13961adc5b8823706b6241c19c84f7066e083a019ca0d0066000200ac06103660f6c056876d141a003c13d8001116a0104009841303261274361859d0c5600e45ce80150b42168c112888706aa26cc4e189c703c612f44aa864314461cfc3d38b0280732ec42d58c37082600ec1098caf18e2))) (q (q (ReplayFast.packedGroup 4 0x223c44b865716061e9c1e182dd1245002e4cd862b07ba16741e885531366076c24e8b0300a61bf43cb8333047e0acc0a581470536120c2fd4005800628142c58a0d00021fb445a804102a628141e8849d0035000e0018193140d000e00c80010042003c0018d3d1a9e28240028a070fbe00545d98c85033611543298daf14060034315801318e230dc336846f173607b43dc88c10b8200746bf801f0016378c589815d163a1c64397876f113226cc506827b195e15fc0048769082606442f886d90ea20fdc37889c3072a03e459d401f80021fb4506827b071e0244123855f0be2017200eca07002631c461b866d001e34f42378b9b03da1ee446085c10006353c50484550fbe194c0058df1141a09ec0b78a031b5e2fd401a87191bc632bc58e8517012200742f8801f053d00865068152803300345068a0704f60e6c210802e801b00645068a0704f6097c006401f83221dba00cc003001e34f46a78a09000a281c3ef801318e230dc336846f173607b43dc88c1195e022460c84550ca6002c506816902d6280c2bf80151b5e14fc00c8de31626057458e87190e5e1dbc23c815303221d440be817b0be2030c0e7807702450066506816902d614fc328827b0002004c23a838f072e04f460389cd094612941f6814716020ce400c8356802b) (ReplayFast.packedGroup 3 0x1400c4007801e000c0038a0d013a00240098049158a005200ec00f02d600c2007c0c1001e00a2000c00100ad006e000816480330004052401780021aa200ac0010191004e0008174802300040a6400f80020422006c0010a99002e00084ea801300042ef400780020362002c001019d000e333800180062814506847902a60bb400280010006281400b8010800b005c0a3848f00d10006002848f140e28342108003140a162c3b6827b000222d402080170016010400282a3000200245038261141a10841cd8003140a162c13d87ed116a18ac1ee89b3093a014c25f843106660b4409c811901aa27341128007015e)) (q (ReplayFast.packedGroup 1 0xc26f4001801e001c5058009000600345068a07003a0da403f80050e12084c008813505de006c00080870059001e00388ab001d00160078003001a) (ReplayFast.packedGroup 0 0x9000e282c00180010c9a193c005801b002d00060008a050012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4800800400008808000000000000000000004a020000420200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4800800400008808000000000000000000004a020000420200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4800800400008808000000000000000000004a020000420200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 58, 77, 85, 87, 90, 175, 183, 187, 206, 219, 231, 234] 0x4800800400008808000000000000000000004a020000420200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
