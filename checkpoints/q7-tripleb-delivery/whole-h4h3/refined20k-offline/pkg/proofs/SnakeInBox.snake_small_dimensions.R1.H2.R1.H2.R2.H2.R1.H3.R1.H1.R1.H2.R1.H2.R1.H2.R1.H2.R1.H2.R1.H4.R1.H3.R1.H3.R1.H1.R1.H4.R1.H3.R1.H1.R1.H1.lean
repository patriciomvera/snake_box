import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x15687c)) (leaf 0x1de2bc5382f)) (.fork (leaf 0x1ae17c2c857) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1b634c6589b)) (.fork (leaf 0xf21d439865) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x19631c61883)) (.fork (leaf 0x1ca1d432845) (leaf 0x12581a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1e638c59873)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1ba1742681d) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee39c63867)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b635469893)) (.fork (leaf 0xfa1b43582d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x6a054)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x10c159) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e639c728e3)) (.fork (leaf 0x1021e434839) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1d636c6588b)) (.fork (leaf 0xd219c32829) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1be2844f81f) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xd619431823) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1ee3646b897)) (.fork (leaf 0x1021c437869) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x14227c1081f)) (.fork (leaf 0x1762b45582b) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 61 0 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(bitC h 43 0 5 (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x63e)) (leaf 0x1822c4578a9)) (.fork (leaf 0xb215c2a849) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xee1cc33857) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ce35c648c7)) (.fork (leaf 0xde19c31827) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1722644a889) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1722dc5a839)) (.fork (leaf 0xfe17c2b81f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1de3ac6586b)) (.fork (leaf 0x15224444809) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b235462895)) (.fork (leaf 0xfe1bc35867) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xc214426849) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15229c52889) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ea2e45a895)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1e63ac71863)) (.fork (leaf 0xf61cc2d83b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61ec3686b) (leaf 0x12a824))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1822844f899) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xea1b434865) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fe3bc758af)) (.fork (leaf 0x14224446889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61ec3b873) (leaf 0x106e06262))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x20230440841)) (.fork (leaf 0x17a2c45682d) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(finish h)⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 90 [92, 74, 122] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x18ff1862e)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf21dc39867) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1aa334648c5)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xbe16c2b84f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1de3b4758e3)) (.fork (leaf 0x2022043c841) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e635c69893)) (.fork (leaf 0x1da1b43284d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xc214427849) (leaf 0x11620c05803)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1e62dc59893)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1e6394718a3)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1da3746688d)) (.fork (leaf 0xe21a432849) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x112a23)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1c61cc33863) (leaf 0xcf597242))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1be35c4b857)) (.fork (leaf 0xf61d439853) (leaf 0x103e00260))) (.fork (.fork (leaf 0xea15429815) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1d62bc5582b) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 63 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e22c4568a9)) (.fork (leaf 0x1b21642b849) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d234464889)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xc758730c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13623c45883) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xde19c2782f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb615429813) (leaf 0xbe15c0f817)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xc21742a81d) (leaf 0x11b806))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1d239c718a7)) (.fork (leaf 0x10a17b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e234466851)) (.fork (leaf 0x1d61ec3582b) (leaf 0x12b826))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x7)) (.fork (leaf 0x1c629451883) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1ca1a432825) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x13625449883) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1be3746d89b)) (.fork (leaf 0x1e61cc29833) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xbe16c2784b)) (.fork (leaf 0x1de2c4578ab) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x15787e)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x1ae1642b817) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1ea1d439865) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1aa324628c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16e27c4c897) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xc217c2d857) (leaf 0x11d80a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1d239c64869)) (.fork (leaf 0x2022043f841) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21b42682d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2402803004003004)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1762dc598a3)) (.fork (leaf 0x1b61742d84b) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1d6394718c3)) (.fork (leaf 0xfa1ec3983b) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da374668c5)) (.fork (leaf 0xf21a433849) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xd619c31843) (leaf 0xcd593242))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1da3ac6686d)) (.fork (leaf 0x15e2444788b) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf61dc3a873) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xba15429845) (leaf 0xee19c1b827)) (.fork (leaf 0x1762bc5588b) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 62 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1822c457831)) (.fork (leaf 0xc21642b849) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfe1dc33857) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1131c7)) (.fork (leaf 0x1ce1bc33847) (leaf 0x12789e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17627c4d893) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x17a2ec5589b)) (.fork (leaf 0x10aa13) (leaf 0x11f88e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1922a444809) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xde1ac2782f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xae15429813) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1622a452889) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ea2d452895)) (.fork (leaf 0xba16c2a81d) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x10117b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1a233464851)) (.fork (leaf 0x1d61bc3584b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023fc70881)) (.fork (leaf 0x1822844f821) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xea1a432825) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x2023c4778ed)) (.fork (leaf 0x1a228448889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1b235464859)) (.fork (leaf 0x1e61ec39863) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xbe15c27847)) (.fork (leaf 0x1da2f45682d) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2b9)) (leaf 0x1822c4578ad)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf21dc33837) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x1ce1bc34867) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x10d197) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1822e45b8b5)) (.fork (leaf 0xfe17c2d81f) (leaf 0x11e88c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x14624c41803) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b2354698c5)) (.fork (leaf 0xe21bc3584f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x12222408809)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x1b616c2981b) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1e639c718c3)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d21a432849) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x10ea1b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xda19431845) (leaf 0xd159b244))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e23bc758e7)) (.fork (leaf 0x12223c46889) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1c23646b8d5)) (.fork (leaf 0xea1cc29833) (leaf 0x105603262))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xee1cc1b833)) (.fork (leaf 0x15a2ac5288d) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(start h 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xc21642a819) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x2023846f8d1)) (.fork (leaf 0x1021e43b839) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1d636c668cb)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xce19431823) (leaf 0x120890))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1be3646b897)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762b4558a3) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1ba1742a84d) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee39c71867)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21b43582d) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x5a034)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x2023045e8b9)) (.fork (leaf 0xda19422825) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1a62cc49883) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xbe16c2b853)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1887092ac)) (leaf 0x1de2fc5782f)) (.fork (leaf 0xee1642b817) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfa1d439855) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ca19422825) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x10815d) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1d239c728c9)) (.fork (leaf 0x2022043f879) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21b43284d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2102202402803004)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x16a2cc51833)) (.fork (leaf 0xf61742d853) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ce394718a3)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da344668c5)) (.fork (leaf 0xe21a433849) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x13e26c4781f) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xe619431823) (leaf 0x121812))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x10f18d) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1b235c4b857)) (.fork (leaf 0x1021c437831) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x15a29416825)) (.fork (leaf 0x1762bc558a3) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 61 6 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 89 [90, 81, 25] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1622bc54831)) (.fork (leaf 0xb215c2a819) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ee1dc39867) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ae31c61847)) (.fork (leaf 0xee1bc33827) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1b22e44c889) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1722d44c839)) (.fork (leaf 0xfe17c2781f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1d638c6586b)) (.fork (leaf 0x15226444809) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ea3544a855)) (.fork (leaf 0xde1ac3382f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xae15429843) (leaf 0xda1341680d)) (.fork (leaf 0x1722a453889) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0xba16c2a84d) (leaf 0xb4561234))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1da39471865)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1c2344668c9)) (.fork (leaf 0x1d61b43582b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xde14427847) (leaf 0x2023fc778df)) (.fork (leaf 0x14227c4c821) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1ca1b434865) (leaf 0x123896))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1a224446889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1c23646a899)) (.fork (leaf 0x1e61dc39853) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xda19426845)) (.fork (leaf 0x1da2c45682d) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 90 [94, 82, 122] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2b5)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf21dc39837) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ca354668c5)) (.fork (leaf 0xde1a433847) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16e27c4b817) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xfe17c2d84f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1da3ac718ab)) (.fork (leaf 0x14622c41803) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e636c69893)) (.fork (leaf 0x1da1b42682d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1e62ec59893)) (.fork (leaf 0x1b616c2984b) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1d639c718c3)) (.fork (leaf 0xfe1ec3983b) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ba3344684d)) (.fork (leaf 0xf21a432849) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023e4748d9)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xe61ac31823) (leaf 0x122894))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x10e1ed)) (.fork (leaf 0x11018f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1e61ec3a873) (leaf 0x131832))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(start h 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1b21e42c857) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2023846f8dd)) (.fork (leaf 0x106a0b) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b6334658c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1762cc4d83b)) (.fork (leaf 0xe619c32863) (leaf 0xc8589310))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x15626c45883) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1de1bc3382f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xe615429813) (leaf 0xee15c1b817)) (.fork (leaf 0x15e2b45588b) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xfa1742a84d) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1021f43d85d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x4e01c)) (.fork (leaf 0x1662ac51883) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xea1b432825) (leaf 0x124898))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16626c49883) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ba36c6589b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb215c2a853)) (.fork (leaf 0x1de2c45782f) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x18bf102ae)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x1ae15c29817) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1d432855) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ca334628c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16e27c4b893) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xc217c2b81f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x2022043c871) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1b43282d) (leaf 0x12d82a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xf617c2d84b) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1d639471863)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1da3346288d)) (.fork (leaf 0x1d21a433849) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xe619c31843) (leaf 0xce595242))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15e27c4788b) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1be35c63897)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1762bc5582b) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 62 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1622bc48831)) (.fork (leaf 0x1b21842c857) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1dc2b837) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b232462889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3545a875)) (.fork (leaf 0x17627c4d88b) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1021842e851) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13623445883) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb615429843) (leaf 0xba1540e815)) (.fork (leaf 0x1d22e454889) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xfa1742d81d) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1da39452865)) (.fork (leaf 0x104a07) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c234466851)) (.fork (leaf 0x1d61ac3182b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x5)) (.fork (leaf 0x14e29451883) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xd219422825) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x2023c4768b1)) (.fork (leaf 0x340580a012223846010) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1f23646a859)) (.fork (leaf 0x1e61ec39833) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xee19c2b847)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2bd)) (leaf 0x1e22c4578ad)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfe1dc39867) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ae324638c3)) (.fork (leaf 0xee1bc33863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13225c4a889) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1722dc5a899)) (.fork (leaf 0xbe15c2781f) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1de3ac718cb)) (.fork (leaf 0x18628c41803) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xe21bc3382f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x15222414809)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x1b616c2581b) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1e63ac718c3)) (.fork (leaf 0xf61cc3585b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61b435863) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023f47a8ed)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1822fc5b89f)) (.fork (leaf 0xea19431825) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16224447889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e61d439833) (leaf 0x105e04406))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1722dc1c837)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(start h 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1762d4598a3)) (.fork (leaf 0xf21642a819) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021e43a859) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1d63346588b)) (.fork (leaf 0xf21a433865) (leaf 0x128820))) (.fork (.fork (leaf 0x10c14b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1be2844f88f) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xe61ac32863) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19a2b44688b) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x108a0f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762b45588b) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x1ba1742a81d) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ce38c53867)) (.fork (leaf 0x1021fc3b86f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1b6354698c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x6604c)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ca1b432825) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1be36c6589b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x133836))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xf61cc2d853)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1568fc)) (leaf 0x17e2bc4782f)) (.fork (leaf 0x1ae1642b847) (leaf 0x20238440861))) (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1b634c6585b)) (.fork (leaf 0xfa1d439865) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c634c61883)) (.fork (leaf 0x1ca1d432825) (leaf 0x12589a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1e634c59873)) (.fork (leaf 0x1aa2d44a815) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17e2dc4b837)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee39c53867)) (.fork (leaf 0x2022043f87d) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b635469853)) (.fork (leaf 0xda1ac2682d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x79072)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1b617c2e85b) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ce394718c3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1d636c6584b)) (.fork (leaf 0x1d21a433865) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xe619431843) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x10e18d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ee3646b857)) (.fork (leaf 0x1021c437851) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xda19416825)) (.fork (leaf 0x1d62b45588b) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 61 1 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 91 [95, 75, 27] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e22c4578a9)) (.fork (leaf 0xf21642b855) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ba36c6685d)) (.fork (leaf 0xee1cc33837) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b22644a889) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1722d454839)) (.fork (leaf 0x1be17c2b81f) (leaf 0xc4581300))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1d638c658ab)) (.fork (leaf 0x19224444809) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ea3746a855)) (.fork (leaf 0xde1ac3384f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xba1340e80d)) (.fork (leaf 0x1622a453889) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17a2d452895)) (.fork (leaf 0xc21742d81d) (leaf 0x11a804))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1d2394718c5)) (.fork (leaf 0xf61ac2d83b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61b43584b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1c22844f899) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x17e2ec5789f)) (.fork (leaf 0xda1a432845) (leaf 0x123816))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1de3ac5786f)) (.fork (leaf 0x16224446889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1c23646b8c9)) (.fork (leaf 0xee1cc29833) (leaf 0x107607262))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xba15426845)) (.fork (leaf 0x1da2c45688d) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2b3)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x820c417811) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf21dc39857) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ca354648c5)) (.fork (leaf 0xee1bc34867) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xbe16c2b81f) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da3ac718cb)) (.fork (leaf 0x12622c41803) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1b42682d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xe214427849) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e62ec598a3)) (.fork (leaf 0xf616c2984b) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e63ac738e3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1da3746684d)) (.fork (leaf 0xe21a432829) (leaf 0x129822))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023e47b8d9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x17a2d45683d)) (.fork (leaf 0xe61ac31843) (leaf 0x122814))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x10d18f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ee35c63857)) (.fork (leaf 0xf61d439833) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1622b41882d)) (.fork (leaf 0x1d62ec558a3) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(start h 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xf21642b819) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1762cc5583b)) (.fork (leaf 0xd619c32863) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x15623c45883) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1de1bc3384f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe615429843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762bc568ab) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xc21742681d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1d239c71867)) (.fork (leaf 0x1021f43d875) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1a233448851)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x87)) (.fork (leaf 0x1c629c51883) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xea1b432845) (leaf 0x124818))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ea3cc71873)) (.fork (leaf 0x13625c49883) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ba36c6985b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xde1ac2784b)) (.fork (leaf 0x1622bc5388f) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1578fe)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0xee15c29817) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf21d432855) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1aa334628c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xc217c2b84f) (leaf 0x11d88a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1d239c54869)) (.fork (leaf 0x2022043e841) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfa1b43284d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x640a813024043084)) (.fork (leaf 0x1111a5) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1762dc59893)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1d6394718a3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ba3346284d)) (.fork (leaf 0xf21a433829) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xd619c31823) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15e27c4888f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xee1d439833) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x620bc1682b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 62 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e22c457891)) (.fork (leaf 0xc21642b819) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfe1dc33837) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1a232462889)) (.fork (leaf 0x1ce1bc33827) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b627c4d893) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1021842e859) (leaf 0xc658523e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x11e23445883) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1de1bc3584f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xde13c1780f)) (.fork (leaf 0x1722c454889) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xba16c2681d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1da39462865)) (.fork (leaf 0x102a03) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c234466891)) (.fork (leaf 0x1d61ec35863) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x2023e470881)) (.fork (leaf 0x1c22844f821) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ca1d434865) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023c4778e9)) (.fork (leaf 0x1a22c448889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1f23646a899)) (.fork (leaf 0x1e61ec39853) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xde19c27847)) (.fork (leaf 0x1da2b44682d) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2bb)) (leaf 0x1622bc56891)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf21dc2b837) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x10e1c5)) (.fork (leaf 0xee1a433827) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x114197) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xfe17c2b84f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1da3ac5586b)) (.fork (leaf 0x18624c41803) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b235469895)) (.fork (leaf 0xe21bc3384f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1322240c809)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x17a2e45a895)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1e639c718a3)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d21a432829) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x110a1f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1ca1b432863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1e23bc758af)) (.fork (leaf 0x14224447889) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61d439853) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xf61cc1d833)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(start h 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x16e2d459833)) (.fork (leaf 0x1b21642a849) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x2023846c8d1)) (.fork (leaf 0x1021e43a869) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1b63346588b)) (.fork (leaf 0xe21a433865) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x14227c4d897) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1c619c32863) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19a2444688b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1be3646b857)) (.fork (leaf 0x10716f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1722dc53897)) (.fork (leaf 0xfa1742a81d) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ce38c63867)) (.fork (leaf 0x1021fc3d86f) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1b435865) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x5d03a)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x202304588a1)) (.fork (leaf 0x1ca1b432845) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1be36c6985b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xee1cc2b853)) (.fork (leaf 0x1de2fc578a7) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 89 [90, 91, 25] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x188f0a2ac)) (leaf 0x1de2bc4782f)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b632c4d85b)) (.fork (leaf 0xea1cc32855) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x19a324628c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x10e195) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x16e29c4b837)) (.fork (leaf 0x10915d) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1d239c728a9)) (.fork (leaf 0x2022043f861) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e635469893)) (.fork (leaf 0xe21b43282d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e62d459893)) (.fork (leaf 0x1b61742d853) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfa1ec3985b) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1da3446684d)) (.fork (leaf 0xe21a433829) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1822f45d8b5)) (.fork (leaf 0xe61ac33863) (leaf 0x121892))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13e2444788b) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1ee35c69857)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xde19c17827)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 61 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1822c457891)) (.fork (leaf 0x1b21642b855) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x104131) (leaf 0x1ba3546685d)) (.fork (leaf 0xee1cc2b837) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0x1ce1dc37867) (leaf 0x12781e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x17e2f45d89b)) (.fork (leaf 0x1be17c2781f) (leaf 0x11f80e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1d632c5586b)) (.fork (leaf 0x19226444809) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1bc3584f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1d22a453889) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ea2f45a895)) (.fork (leaf 0xfa1742d855) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ca38c62865)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e2344668c9)) (.fork (leaf 0x1d61ec3786b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227c48821) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x17e2ec5783f)) (.fork (leaf 0xea1a432845) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xca15426845) (leaf 0x114a27)) (.fork (leaf 0x16228448889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c23646a859)) (.fork (leaf 0x1e61dc39833) (leaf 0x132834))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xea1942a845)) (.fork (leaf 0x1da2b45282d) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 90 [94, 74, 122] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2b7)) (leaf 0x1622bc568a9)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf21dc33857) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1aa33462845)) (.fork (leaf 0xde1a433827) (leaf 0x12689c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xbe16c2781f) (leaf 0x11e80c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1da3ac7186b)) (.fork (leaf 0x18622c41803) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e636c69853)) (.fork (leaf 0xe21bc35867) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x18620c21803)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x17a2e45a8b3)) (.fork (leaf 0x1b61ec2d853) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1d639c718a3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1da3344684d)) (.fork (leaf 0xf21a432829) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1822fc5d8af)) (.fork (leaf 0xea1b432863) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1121ed)) (.fork (leaf 0x11318f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xea1cc31833) (leaf 0x1318b2))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d62ec5582b) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(start h 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 90 [89, 92, 94] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x16e2d459893)) (.fork (leaf 0x1b21642b819) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x2023846f8d9)) (.fork (leaf 0x1021e43b859) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1d6334658c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1762ac4d83b)) (.fork (leaf 0xce19431843) (leaf 0x120810))) (.fork (.fork (leaf 0x10613f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x19626c45883) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfe1bc2782f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xba1542681d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1de39c71867)) (.fork (leaf 0x1021f43a85d) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21b435865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x4f01e)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x2023045f8b1)) (.fork (leaf 0x1ca1d436865) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1a626c49883) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ba36c6585b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xea1cc2a853)) (.fork (leaf 0x15e2ac4782f) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x18c7112ae)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1ea1d432855) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ca354628c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ae27c4b893) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xc217c2781f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f23a472869)) (.fork (leaf 0x2022043c861) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e635c698c3)) (.fork (leaf 0xda1942682d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1b617c2d84b) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1e6394718c3)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1da3346284d)) (.fork (leaf 0x1d21a433829) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1be27c4781f) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1822f45a8ad)) (.fork (leaf 0xe619c31823) (leaf 0xced96242))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1da394668ad)) (.fork (leaf 0x15e27c4780f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ee37c6b857)) (.fork (leaf 0xf61d439863) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 62 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e22c457831)) (.fork (leaf 0xf21642b849) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1be36c6b89f)) (.fork (leaf 0xee19c2b837) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b234464889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1021842c851) (leaf 0xc758723e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15623445883) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1bc3382f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0x1ba1742d81d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x10817b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e234466891)) (.fork (leaf 0x1d61ec3584b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x85)) (.fork (leaf 0x16629451883) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1ca1a432845) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x103145) (leaf 0x2023c4748d1)) (.fork (leaf 0x12e25449883) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1b23544c859)) (.fork (leaf 0x1e61cc31833) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xa213c2684b)) (.fork (leaf 0x1622bc558a7) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2bf)) (leaf 0x1622bc56831)) (.fork (leaf 0xc21642b855) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfe1dc39857) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ce324638c3)) (.fork (leaf 0xde19c31847) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b22644b889) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1be17c2b84f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1de3ac7186b)) (.fork (leaf 0x13224444809) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ba3646a895)) (.fork (leaf 0xe21bc2782f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x19222424809)) (.fork (leaf 0x16e2bc53827) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf61cc3583b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf61b43584b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xca18c22825) (leaf 0xd259d338))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1de3ac738af)) (.fork (leaf 0x1a224447889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1b235c6a899)) (.fork (leaf 0xf61dc39863) (leaf 0x106605262))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1622b45282d) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(start h 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1762d459893)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1d639c728e3)) (.fork (leaf 0x1021e434859) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d636c658c3)) (.fork (leaf 0xd219c32849) (leaf 0x1288a0))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14227c4781f) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xd619431843) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1da3ac728cd)) (.fork (leaf 0x19a2b44888d) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1b235c63857)) (.fork (leaf 0x1021c43786d) (leaf 0x130830))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xf616c1d81b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ee2e45b837)) (.fork (leaf 0xfa1742681d) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1021fc3783f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xda1ac3282d) (leaf 0x12c828))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x6704e)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1c631461883)) (.fork (leaf 0xea19422825) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e638c69873)) (.fork (leaf 0x16a25449815) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10c611266))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1b23542c855)) (.fork (leaf 0x15e29c4782f) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf4631185f2879f28a45168b8e876b276c1da43cd943a285c5c743cb878a0f1c16a43c984ce26b41dac9df05b90ece3818b75020a0ec6097813105b50ebe5968b1d0bf50eb631385f2875717cc1d4c3c1077e0b52133cb811352099c4d643a7a022408218dc31b1ce90e9618d8e7287470c6c73843a1863639ba1c8c31b1cd9046e08d8d8a871f046c6c4438d8236361a1c5c11b1b090e2608d8d82861b0c346be4387861a35ea1b7c30d1af10db61868d7686cb0c346ba430f861e357a1b1c30f1ab90d7e1878d5a86bb0c3c6ac435b861e355a1acc32519f90d5e1928cfa86ab0c9467c4353864a33da1a8c31719b50c7618e8cca869f0c74664431f863e32f2194c31f19750c4e65683290626327a1a6c32919350d2e5b9892686932dcc368434796de1b02054cb71015102365b6808c80af2dc402b434596ee029424e812086871cc4462434187760b5219fc79310210cf65bf85a306770c0c1bc405180a20134475875286570b8c37e89810df50c9e0928b7686433a1c7448305860a2dfa18dce69000239aa18cc8991136227444f82dd12d625bc5c7402796ee04840138126862b25fc5c0431194ba297c16c430f9aa60b946aa430d9ae21e7c6b9430b9ac22f146b141a79b1a069c6c7411b9afe0ba46c0410b9a4e042c694400b801634e46938d290616002c19183251a72046c6768cfd1a1e002c69d8d171a410c2e6808bbd1a05046e6948d2719c62ecc672400b8656046c1928cff064633c41908ce1063a3344187830d06220c5418c830b0016407c80e8c608017002c637430b861631f218cc319190d0c5618a8c9486230c44652430d861a32d2187c31b1985046e1928323062e0c7418f8d131a2a34046818cfd19da33bc6718ce519ba332c65e811b06260c3c64e8c9f193232340c48c8a823732b46538ca902360c9a195cd171a490ca61948c8905c2322a194c30f19190c9e3a18b76864b33cc1738cf486470c5c1908cde862f0c8c192831706260c3c6578cb11952327464f8c99191a061c6454325863e32fa191c31d19990c86190831f06363302190c31d199d0c7e65b800319710c7666282e3198d0c6e186831719650c36188830d19450c4618a831119250c5618c831519090c6618c831b203a406c62f431b801631b218cc30b18f50c5e186831319410c36188830d19210c4618a831119050c5618a83172036406462e4317801631aa18ac30b18f10c4e186830f191d0c36188830d19010c4618883132032405c62d4313801631a2188c30b18ed0c3e1868c7f061e0c4480a901318ad0c460058c64861f0c2c639430d861a0c3c80b901518b10c3e0058c66861b31d4185cb7118e1002e5b68c628013002460a800a86130024609800a860f0024608800a85eb0024607800a85d70024601800a800f00245f0800a800b00145cf800685d300145ce800685cf00145cd8006800700145cc8006800300045cb800285cb00045ca800285c700045c9800285c300045c8800285bb2dcc5b78b8a85b72dc45b68b8885b32dbc5b98b8685ab2db45b88b8485a3002c5b58008859f002c5b48008859b2d9400542cb96c6002a164cb6100150b1e5aa800a858b2d4c00542c195de002a15fcaeb00150af6574800a857728ec005428f9472002a139ca37001509c6498800684d724bc0034267925a001a132c92b000d098647b800a84b71eb400342538f56001a128c7a9000d092e3d3800684931e9400342158f46001a109c7a1000d08163ba800284071dc400141f78e4a001a0fac723000d07be390800683cf1c7c00341d98e3a001a0ebc6f90005074e37a800283a31bcc00141cd8de2000a0e5c6eb000d071e3748006838b1b9c00341c18dca001a0dec6e1000d06ee36f800683671b7400341918db6001a0c7c6d9000d063635a800283171ac400141898d5a000a0c3c6ab0005061600386a90009060e00386a70009060600386a5000905fe00386a3000905f600386a1000905ee003869f000905e6001869d00010566001869b0001055e00186990001055600186970001054e0018695000105460018693000104fe004868f0015046600486890015045e00486870015045600486850015044e00486830015043e33f8008821b19ec00440fb8cee002207cc675001103de339800881eb18fc00440f38c7a0022078c63b001103be2e2800881db170400440d38b7e0022062c4af0011030e2568008818312ac00440bf8632001205ec317000902ee18a800481730c4400240b7861e001205ac30d000902ce1858004815f0c240024097860e0012048c2d10001022e167800081130b1c0004087858a0002042c2bd001101fe15d800880fb063c002407b8316001203cc185000901de0c1800480eb0604002407382fe0012037c159000101b60ab800080d703040024069817e0012033c0bb0009019605c800480c702d400240618166001202fc07b0001017603c800080b701dc000404180ea000201fc06f000900ee0368004807301ac002403780ce0012019c065000900c6031800480530184002402780be0012012c05d0009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xc37646a785d628f2352c96316f91a8e4b08b7c8d430b940ad44b185d612c234fc2e90f5d1a761718080820b04145ba40fd81fa2dd207fc0ff16e9040e0818b7480570b84015469b85ea171a038c00300e11a6617287768587001c161437b86f62dfa34bc95916f91a564ad8b7c8d270c245af469192be2df21c1c38316fd0de61bc8b7e8d1f2c2c5c1468d80122d9a345cb0517051a264608b7a8d0f2c345c1468596122e0a341cb071705048e0918b76824304845bb45f58bea2e0a33fc27f16f50a061408b7a87b30f645bd467d8eb22dda33dc2e30df519de3ae8b768ceb1d4c5bb46738eaa2dda334c8bd16f5196645c8b7a8ca3002434045498a8a15245c6462d91360ff21afc79108450d5617288450f2e1dda18fc35f06aa351c6a48d3f1a7a345c5ba813716ee349c6968d1b063e34043998d0286ab0d54693862d16ea345c68d831f1a02033c681464d85460a12322c32f066a0b52321c62f02ee0c5a320c0e301be0b5231fca09188a283a31ecb77055e012c090463b9b7e207c6e044c189820b52093c12716ed0df65bf837906fa0bdc01d82da8c732b7c31bcab1188e2aa22cac59519550d561aa8d3088ff11fc7f2463388fe3f8a316c3551a65160e2c18cd68afb15f467346259702245451389a88c3725745be46199f7e16cc7e0460f8b5a166c5c6460d970211bc5be89151361182e70888a11c25182679589e11e59181e4a1833114151816416822105ba001416d45f99c9e0ab472645ed9c3e38445ee8e128bcb279c5c745e391c622e22f0c7311171177e18185368baf05dc29a45d381ca198414245cf93ba27645c743d187a22e0a2e2c71307cd170e2d4819b0ae9170635e895a8b7f1eec3e182d88b6f2d6436142ad91ce2dec15688f316ed16ae5bd828b08e509ee5bd828b04f6167e11a823305a90dfe389875286af1e74404435196fa06f40e38958864b0dfc5bf43238fa61f5416c43178b621472187c2e10d710c363e787c705b10c2e5bc8875184e21c2037c06f01220b52095c98112fa0b6208dcb77064e2ec4095410b957e29342a741099db60e7c76e40eb941a3124504400b8616167c08d830d063a35bc187835706a2002c18b8323064a353c69e8d511a02345c0848d011a7a334c0758b748213336c677810b1a06340469f8d3d19c63394084873b16ed042e67e8ceb19f63444690810b1a690d461a88d0b1a2e347a1abcd1706ae348469b800b1aa1167e0d38d98861736ac6d4859f0616366a2cfc31d1ad60e1c1c78363834e365a18ec3630b3e0d5469b831d06ae348a2cfcd4d06aa34c46938d291a9634fc5e08d3c86ab0c7468b8d1e863f0c4c683431d86260d44686431386aa167c2d5831d063e165418945ab8b0633622cfc57d19d116562ca8b7719521b3c6534595994e015465445939cb6001c72e45919d2a001474b458f9d46250c752458b9eb210947ad45899f6a13747db447f88fe3f843048fde88ff11fc5c14585a0020c248014359a0120024805435786a234441ac857d064633b21a8c3570b0a160c1a845858afa33aa2c1ccd316f233541f441a79b1a069c5bd87d71b1d16063c3886c8afb338c0538ce48af30bf419782d28ae72de43c38b791636234c439456b90e62de21eec3dd05b115a65bc8249042621ba2b1c80d042a072c16e4561934e2e022afc2231719085640482151019155e7958f2d13da2e022a8c22103b50d061db83408a9f2aac61b8ab28a9b17e45c1452591c61d4a290cb83167e294c58240b3882202cc20b451d860614b228dca4914960b62287c04d06f1141629f854105b5135606880d505a9134e26a84d305a914064b4897305b913f613d828517be231227dc9a9170113e61da841309eb27a44f782dc897712ec55444ef93d2279c4f782dd09cb209c5c744df957e24dc55544dd95922df226cc54102c6143226bc54102c6143a257cb7b054e12b60cb83d889570c0c5bf44a785f614fc251c537178e14c202ac05516fd128617d84310825127e03a82da87eb26541fa448f96f61ee442988ba805b00b45ba4485926a0b62240c993126a282a23fcfdf1fc22c7c5c0447d90223064407447b94ae295416c44799b8a376a23bc90b135d04a60948b7688eb26c45c0440596661012239c27b16f511c67e482f51f9511ae5eb827a88d30abc095446782562dda232c2dd122226c222fc8eb11de0c9a092cb77175e0492053c0a70e2a2dda226ceff1e29110e7b282eb1ecd109e7f58426887b2ddc15381248877131c2f9443996fe16a41be441f883e3fd2213c41f1fe5109624f8b7e846f08dc5bc842391362252203cb4b080d10867cd85431f39107e7f783071fe1103e42a885305b110261e98b04880f1e7444543ff93220ffa202cb3d171d100e428884f05b110063db8ab487ff263c16c43fd912a310444643fb96622cec5c743f996f61efc460427d84fa2dea1e4c3c9170109e613c8b7a87ef14cc5f6853487eb264c16c43f396fe0e045f5837c87e324e4556438187022dfa1f7c3070c850a0e5bd82a705050fb61418b7a87d717dc5c143e98e062e0203dc5090a2201ec29f82da87cf2d0c44543e585ca210c3be877687c705dc29643e19706210c1efcb1d160d0f763cc880887b70b943be87bb0eed0f661418bdb04f90f5e58b8ad116bd0f5646788d1171d0f4e52c8a5b05b1) (ReplayFast.packedGroup 6 0x2e023e1cb810e021e82312cb81165618923e0c2d90f5e0c3a3dec6210c621a2a3cac79511251eee52e831106460c3a3d9c52d08221e7c05383fc83cb23243d988c4829f077c5e181e4829b053c0a68b8c8f73196461886b48f5f1f243e282d88f5b068416a47ab8f7a1ee416c47a98d7a0c3a3d3c4b9096e0b523d2ca6109a22e0a3d1cb810dfa2cac3d0cb81122a1d82211c79508451e163c286c28f2723243df88c4898322546168890897f12fc26040d7805e035c0cc802a8f1f0c04169478b91c223123c4cb830c4e17cc3bfc231045e0b523bcc197033a19623bbc28b052a1ad20b8c1710d41133e26784cd05a91dd60ed8bcb03b91dce104820d05b51dc6150828b032e0a123b7c7290cf51db65278a5105b11dae4a08a088ed3245c5be47639e6e3c7c7818f0c85bf0b7c3b0cb81143613ea3aecb7b0f662324344475b96f61f2439b86588c2f25a45be43d78a7a185c29b430994420c2446883d68df318bc0ba852c8def3dfc7c843a39eea3d441d146f59e5e3cfa1b7c36f1e411bce7848f208de33c2478d46ef9dc23bda376ceb71d95163e75b8ed086a70d4c2c745938b26163a375ce171c591ba670b8e328daf16f470046d59bda3802336cded1c0d0e261c48dda834f069c6db466b9b3e36da2fcc1a71b6116466cf8db087230dbc37c8f1c86df0dbc37b8f0a86df0c8437a8ef886430c842fc8ee286430c842c88ecc86430c841a9836f072239fa190c3211d710d4e31a83530de6391231ac6350de238ba31ac6050dde3862302c5bd0dda380a2dec5bd0dd637ba2dec3890dd237721c4c3650712371a1b2c1a706ca36ca0d3c35b034e36822ddc825043218122c4cb7b0f92238c39688b88b0b23441848a2515a22ca45af44a995ce24a2243cae70dad0ae65ad86d481630ae4058447f8952121a1a6c5bd0b7501662de8058815b18d405642278cda089a047c66b011d0c4e1898d2d069a16246a2435b86260d6c2c28d2e88e311c423f46fb8df611fa381c4710e051d6637d87028eaf3e647d347559f2e3e9a3a9cf991f491d467cb8fa48e9f3dec7c5474d9ef63e223a5cf490af91d1e7948f3a8e873c9c79d47419e523ce239fcf271e711cf677f8f168e773c0478a47279dae3bb2392ced91dd91c8e76c8eee8e430e84761431b9c720c6a38fce3b06351c767078e228e33383471147179c1e389238acde51bf5002e0058dd28e0f002c6e843138e0e0c4c68447079a0a34721accff906b10e3e7fb8358870f3fe47fe43639fee3ff218ec31d1b750d3e18e8db880170c740058dbc863f0d3c6d1431d8e0e0d8c1c78387063e0c746b64707869e369a382c34f1b490d667fd8358883f3fb420f447f9fba11fa381cfdb08fd18ce7ec86328dff3f5c31944719f6611c237dcfb108e116567d785948b173eb42ca45839f56160a2becf570af90e967aa83a488873d4c221858b1ebd110e2218f6a8df33c1c37bcef50deb3b7c2fccec90b230c8475a43a19d0a0e821c6ce8307190e2e740838a8b1f39f41b743218722163c2c88e7b06423a2a2c8c5911d31163e2c78ea68637392c18d436d9c920db21aece4706b9164e721835287231bcc1c885931c8217e472845938b26397a379ce2b0de33854377cdff0ddb37ac375cdd90dd3370c1c4cdaf06cb069c6ce435b9a860d320d3c589034e0e241b28d651a820d6a0d3c1a71b21162669585859a0a3462194cc9906510e9e64b832886b30e9c1ac8585200d0d661ac900e874f0e9c2c48585200916261ac900c88e311c47e385891f7911c62388fd08b2b16547e285891f7516562388fce8b07160c7e185891f71160e2388fcc8afb15f42c58f628afb110c7b743a5874a162c7b043a588863db21d1c3a30b163d721d1c4431ed10e861d083a306423a4a1d1c5911d410e862c78eae871b0e341d083211d210e862c88e9e871b163c756438b87160e341908e8e871b164474e438b8b1e3aaa1b7c36f07160c84746438b8b223a6a1b7c58f1d510c6e18d836f0bf239621b7c5931ccd0db61d2836d0bf2395a1b6c5931cc90d761d1835d0bf239521aec5931cc50d4e1d083530bf2394a1a9c5931cc10d3e1a7838d063e35a41b7434f834e36521a6c34d07160db41ae8d66869b069c6c9432986a615f42c1834f06520d342ca46e7807a2dd2372cf4f1e9a287c5c044e593ba276427283b489df27b427743ab970618841d546e39706189c1d545e59e563cb42ab85e48dc32dec0d285aa8d032dec47185e08b8f18842ef4579800215e20adc2e5097205840ad408185c6031c04f80808a8b17845bd44ab95be2b8c255853687870b8c0518080846f08b411b42b5855a0ad21d6cb8307860eb21c9c825043234fc69e87650c0a05145ba42f58b360bd42a283930b8d169e20b8bed08310cae39a883f065500262d38009092a195c34046df88362ec420a46dd9416308c509427f96f611cc5e7827e8bf72de443a8c1b10e502f605b80bd0a19064e174854102da08240b181928bef2e0c2fd8bfd0bed17f65c185fd17b617da092c12502511b6e2fd8b828be717cc5c146d98bfa2e0a368c87116f11b0e4378b788d83000448246b9860e2d5a35bc005126519e61848678820304045ba46b5917e2dea359c8bb16f51ac64d78b808d5f26ac5c040a9814e02a2169c00105a51ab60538b730e2d1aae4d68b808d53))) (q (q (ReplayFast.packedGroup 6 0x1bea4f8c6e50e950e8e4fb86e50745160e30c858288871b94221470593ea1c122c9c8c10b250e2e460838a871b23041c6472191821c821a7c9f5069d0c7e4fa831e834f27c44fa81a6863b27d418e435393e223044fa83528daf27d44f886d68c0b27d44f88604872327c446089f507210c864f889f511820c8477b4a7793e227d42fc463593ea27c431a4a6d93ea27c41c4436593ea27c41b2435b93ea27c41ad431393ea27c418945bd93ea27c42de8e068e2b002c38a436f93ea23044f8836e8eb318643ac44718c3211c2381c6190e05165630c85948b1718642c5474f93ee1d3a535c9f70e9929a637283a48afb1b947a5857c94c727dc7bb476993ee3de232bc7691701168631585a109320ac432b865094c32dd409880350209296e18084108b132dec2c488e30f960b64394865894b3077401b81e28bc7178c5bd45658aca137455648a5836e06e416a48a3914a228c16e4a51884a28bc5bf8a4f86061042526cb77093a049c19380a1009a0b52522c8e30f962312081c10317420402521c6af18861aaa520c985130e0b62219cb77019a049a1fcc84d07f110ae215843317190fa61f48b78947b2dec0cf85aa9477238c4094a3985420a0251bcb7b0546032c33f4a3596f60a2c0d283ec946724ec513ca1b141528967638eeb14473b3c7588eba943b27dc3728f7d1d8e3af47678eeb1dfa3c447918f351e8a0e947bc8f850eae3e047bb84431e823cc478f8f0d1df6285e7738eb10dd91d5e30c8f95129e1d5c381858b140f107c37f842713d528064468c39111527f63308658926323844258930907720ec5bc4873958e21ca383cabf1565002e4fa8707001624ac6d6400b869e002a4fbcf710f4a3dca4facd6102ca358a30cc61916fd27c61948b74918323045c049eb9ffe0d623f8c7f117012796395870d0cf5278e03180610201276e06581a31321275e0d285a30ae91ea639786cd0f51273628083f2939718ec6cd49c98606271e2d1852c93831e444dfc825102125ce0d1897293632e0438089ef0ac1010e021802d005526be7638ece8b6b16d42d28aac895f2dec06584ae935b2d045298b0e93570b6418689a98e5e1b3418749a79a7e04dc69e435585b21e041868b7905b2146c1aa49a5839a062416c40db81b6036450549a38606124420d499d8e561cbc16c4871917a1e74438830c932f0b6423d879b07b523a65be8a1b11d126460268972931f291c5874973805e00aa33ec1b3038a19ca33ac67d032219d24b7cb8316861a124b5cb430c62106a4b4c5a50ae91e165bc889b0f092226563840084cb186c13286948f1b0b64186878d1111258e17f82d292c3184c2ffc6010bfd257e40b87911025257677d886d9e263c8c436479596821e5245cc8b90d49256e1ca82da92b3188c2ff4095812a21f24abc57717192556282850c92a73e543ab8869129f10847d0490992121b024a5cf8f1f3d25260b6854107ed251e0f8814e92672de444e870116f21b0c61286d092631c3444543139a2e0c4a1d3c03d01f90ca61d3803d065124be75d8ece925b065c493492b9b7e08446e049299e5610dc796492785b61dcc492c035029d2486272880c923b18bc18184111802107248dcb1d16f1246627286a7171d22261888888922f14c45f5853492273e047c742ed97021da45b682ec921b0d8c1c749079b7e20b46e049058c62188434249039bd237c2129c7911022094c44a490195f62aa247fc7911126094c40848fd805e053a47dc12901660ec247cc13116ed23de153827c91e3076444a44f594ba23c20f3cf2b09ea3cb20ecc1e703b21aaa0f7c1f703de1aaa467cac7155515ae5bc8783119e15aa47ac47503ea13ea479c3010a5918b63c8862c91e3242c36048ef85360aac43048e98ed20702473c333065a0b5246ec22904560b52469c29b04f9010602082d491a336fc4128dc091873e3421087511f263e8443448c19cee1da473c48618a7a218245fc91514dd22f63ce8adf06ae06cc408486d8e8e1d8c3a58f450e9a0e9443648bb814e1042441c899110522e660b86a29167029c442479591361e52457c6fd05b1052e1f480fc828b34fc69e814502960b6a455c69905b122a618084a2910b22145bb45af855216bc328488985b21dec34c488785c2167a442c2a70241220e44f8b8e91033c8c79a487f839606ec409487d81061a7243dcf351e8921e60bf817b0376158a06bc04f01ad21d60de818f0ce503b60768b8c90e716fc55548718e22222a437cadf06ad21b63a88f7910d221ae7c28f931f4121a63ac858b083e1bfc1b18427071d12be2578b7a90cf2b8434648618a762e3242fc1bb038e19ca257c28b095d215e11687f5183e08da42ac89d05b9214e1548b8c909f0ccc196859e908b2b1c3db8adf1559207e3d887b505b120766f88e0490332df435f881890372b1c30d4819958e202e30d8c430d21201637e867a8427084c2fd4801913a1c2c44847fb96f609e45e6867e8ff31aec18747f58f22226c449424b84b6092c44947f396fa2afc232c91503831a540e086a487932e041e483b50e0211923f8c3b505ba244435847ed8afe170a3f5cb81122a2cac27d47e98e1e19ea2ccc5990ae91f9e3e885aa8fcb2dec144829907b11f865bd8289052e19fa11bc791046d1f7e3ce87131696222a3eecb7701ca0a8c09047d7965a) (ReplayFast.packedGroup 6 0x124c2084b359706291c5cc489f966a227c44747699c7e0a5471e431d8ed20c745e28db4863b0c746e64bc59b7e37045ea8dac976f0cd42d185748ecf3bcc778898317011d9646f88eb176e2dea102c7650ece0b720e9c1d3040a0b625e0c461177f11b42318b8c8f9b2dec46f87cd0cb10f8e31183e2977b24ec3fc4bbb927228fc56f8abf156926460d4899093ab029c18289d5093a1042394c7290e5a0b625dcc20f04162e325dbc0e516ed2ece5598c3315512ec618b85b1060614be602852e975f167c26186a0975b3cd45b28ae69753366c3358dc91b9624ac6d68590974f2dec06c828b08d72dec235827c974b2e0450f86aa9747242c09586c0973f0c3440446cf9e623ccc3048f190de10156367805516ed2e764bf8b80973723ac1ab4b9992fe2e5e58c8a688e3b238432c44d18c42134418b47178e3a1c5c7088e131c122f746fe4b95943625fc50a4b93845a28da535c011002e0d0417e8491082129a65c1868318821a1a4b8c7290e5a0c42460c0d9019e1aca3a7cedb1dba25c45be40378a1a078c0ee80370a0913f627e86b28afb15f43a7438b8afa29aa1aec35d07150d3e1a78dcc8ed30c746e7474f8ed21d3a221c7691f0d0e862218f2f1e850e361c688c107423b12531c38d1d8120ae1c68ebe8887110c53140e99e8e29a2073c0e701d1209e5c081e71056209c2f245b38b662dfa14ac29516e92d8e28d8b6296c300545b046f582b21bd25c8c15502a2250457648579076215a3f4c9750dfa1fa25aac97f15451ee64bc8b548f6b0a9c3dc47a98f6a1ea21fcc3f916f52646064899097172b7c5bf83030b6614b227ac93709e92e262488b7e8fcf1f2c3f3476f907e1bf43b745d78c46175a4cbc179132d09e613c8b7a9487290c5c0497381aa25ca115c22b01ce0eec1e1480b90162df2046c3e9011919ae382866a970f0ab447083d8970b2ddc04c812690ff20dc43f4b73855a0a8c5004b71928224fc16c4b6f967e1a1a091cb7702522eec091435586aa2de2265cb1d0d09132626484cb05a92db6420868296d72e0c32f85f496d3245459589b296cf24545be4b659e8a29a21f0cb8314be0f820d7c1af009e00aa5b1c2d9061a1e5c41a8b5c96c3133c4b14b5f970625e458e883912dd2d5e4bc8b5681d303a416a4b5d8f021a625adc04d02511a4e594869296b307140c8881296af0c445aa4959845a25625aacb1d16a720e455d4b51932e0b62261c4c3098a0b5243fc6fd10fd2ce624b8460966f2dd406c8102932f055c0a98835132d037606e80e105a91b9e3738694819f033c5ba4b2f96ee049c5d38128965b146c2a749f193e229aa592c93916f9243e1cc890f17192c861b28a6d08f224ac6d6446796ee049c5d48466963f3cc458bca631e82110a425c8490cb1181e5138606887b2ddc029843c881b103478c48499096212416c4b138042007c0a28b74962323845bb4b0d8cd230fc359487b9e4621ec534490f9db60e7476e46f58a36243c36043999dba3b6c1cc8b7e873b0e745bf43a38dea0e8a585cb77093a014c0944b0993062e02242c93b09092c1e39b873508f52c163e98a5715512bf64488c29111d1f5e3eb8b7895ef15040b7891695e71f1c56f8a5715612bc65bb82a3024d2bbe0cf81a305a9040e0818b7495db2b7c1868aa8828721840a181490a092bae05d82da946737f43058e051c350d6e5ba8d1706b521ae3b4886a8c333e4c30c4a2794362df229ac52d016a14d24abc989131a0b6243fc98d0e2219ea207cb7b05b2103c39a86588a9304cc09a85490761186e3988a268bdb15ec4ab44819c4217b46fe8e0484cb186c132887f05b90a0650d897f1466120416c427985022ee413c4a27931628bc31f421f92fe289a0efc28b03bd086e10d821f17192ba606380c905a92b9e3b48f8495c70c0c36f4ad7814a1052566c8cb159a1a4a56ac175122d2b4e2d2852c95a3169429a4ac98e6e1cd416c4ac587d21d8255ec121176e048a557cb7b0e6e2aba55dcb43161d105e18286de882b105c5f48414893f078c52c849e955f05540a88aaf16f510e60298438956f011c0924a9995320b6a545ca8b16f52abe46487ab0d652a8e4208b1d161d2a864268b41161d2a7e001843105b52a760b9852c953727a416e44779702286c23b4a9980060b7254bc9230d811dae504876b152d222656f8888952f24fc207488992722222012c02502352a4e05381288f732dec156884d0f712a3e0238b7695132a245bd48cd82660b0a39cc73911f22332545c8df0eb523e639888f916e92a2646f875c919b2dd4466803501fd2a1e193806302411cce4fb802701660b6a067c0cf0e662dda542cb77024e049404c80470a0909ae35281c104d60b723f4c72b0fd127de5bb812f0136049a033c0fd00ce03fa2ccc5770b3127d66df8dc10432088416d49af893a254e052841091871e7c3ce85308e9b04cc09a8b8c8e9702fc16d46e59f1a1d443ac841f1f263e842c586ff084e27aa204cb83168210221adc31306b6269c69346199f42162c37f45f985d20b721c4c61912a50ca64fa8dad16ea0ca468b85f908f2272c1c443a58c321b944fb8ed50e46113439f874b0e9a230c7c28f79074a3d1479a8f231e223bf44d78eea92bb186437289f71dd63bf4772895c90db186437289f710d929fe30c88c290d3186443446fb8c32)) (q (ReplayFast.packedGroup 6 0x162c5034cdd89ba2ac266dcb8317ae0f7a66cc2fd05a5335e51f87068ab718d42c940df81be028409045598ab2156c16d4cd58b462dfa669cf0f1e3e1b3c7814cd181362cba667c29f064d333611781708af315e416a49ad963a26b2665c0a5157933265528b0714152ef65648a0a94231b245de45f58fae28442fa81610795331e50d893914292ca65948b23171d3006463829c8c4b30041e441f5957e2cac312860d0dfa318c0fa470f8e1e1dba2f1c8e30bc630ec3344cc586423ac2661c7f11983306c1e44cbf94a62cfc55148f1913a23c265eceb1121e32ee37686ee952f242c54b4cb993be290a65bcabd16ed2db65c18b1d16d916065bc8b2b0b0132d670888a11c2532ce472868c923f2dec3df88410d65242648f890899631e5c34c4caf91be2312656cb7b0f7e1aca655c74d0235285e6d68a1696bb1f1c3cb8b5c99532e0c310878f194f167c2f94a1794ee285a652c9f10ea131ee238863318f5328e49482db153f3cac2188f2c942f11e44e58b20905b3b1c75e8ecf142d05a67958f2d12522a7c0f3415d82d205720e2c825105a0b720c8c191038a20320f7c26703de0b72650c83916821a1230ac6150bfd327e4e88406993b05940f14c9b913a226c3f84c998fae0ebc2898510992f059428648d396f60a1c4694c7f9706180430886d898f7107c213890c8af30ea42bc46ff8dfe109a634c6010c062e32508c7d7165614223b3ca2f14210d6e634835a8e771d9c63f873a93d731fc4f54a7f98fe110c53f4b2198f631a459046e598fe1b921c4cc7f07111d5e63f875692bb1d9c63f895c874b1d9c63f83a4943b31fc3b38a1c865331a463d832890db31fc436476998fe29fa377c7670ddd1cf63b3873c889b1d9c22641a798d2069a1a9cc7b18d20d4a36bcc6918f61b5a302cc6918f618121c8c76718f631a43b4839094ef31a453b463598d231ec31a4a6d98d231ec536436598d20d92189cc69062511e663d84788b7b31ec63485bc801731ec0058de31bf50dbe3b38c7b18d21da41b7441f98fe107a213cc7f084d32563b38efa992731ec6f04bef98f6377a185c7671df90a76185829c8c272e0c30086130db12e1628885130db121563668b9e8da3226c42a46a182c21a8214ec6d10bf61f5c5f7413998662022078c29d02722e12076c50d01da1424078850c864331ec3b38c691d8e0c82503cc7f0e06281a648ce1d1bd21b52647c5b30b4a2aa2646ca530c711b1e36387f899171ba41ae4c8980aa2022137c0d101aa1e9c0658b7701b209bc13b80cf191603640678c891701322e5c18621170232145be4c89979a2df2643c4dd1555321649c8c8495d723844198792807701ac01d8aea8937126c3284c859436087c36e8b090be5320e5be89390a9d05760ae86a099032e0c4bf84ca98ff3f9c3188fe88e2b31ec6f0871498fb382c2404a838f3e18c45418916887310e45bf43518f5e238c46241c796fa0d440e38c470d4505c60b0817098f7375441d8dd698f32e0c1dc86270a99185e76d86171db915365c1854d0be531de01c82da98eb3e3c7988c3698e72b9c7c94c71879a11d23d6c7cb0c7106a60d487ac976b1bac2c9441988322ed420d4c6f8546069414580cb0cbe0a12433ca3110cd31b66348b771a52269c1b24c6b86b631a668080cf1a052fee6f98e0517f5319e09586dc98cb20ac7694c63926e24f416c4c6185aa317e05184108a9b301c2a64c5d907a20fc16c4c5b9702158462486ae92772e0450d84748f5324ec3d44a9d899e0c0c54e4c59835206841e547df91d61f7a62bcb1d107224122fcc43113d217e2201c4031209314601e86a292a718bc4a94c45860618bc4d74c4386ba386c7184c3380ca30ca61cc5f10bd611ca61bcb171f0130d65bd82a305160f641f68b7910760f7a619c50511851a1e343868a9863026c16d4c2f8076048a616c1610a1130ae4778a86984f05d40ad435d8ed20d722c9c7690b250db63b4836c8e3f1da438f431b8ed20c6a190c7690641308e6118b80984b2e041f48c23963a13ea60ec45108ae1042343cc3d0d0d17e62fc82da98331f2c471880c982f2ddc0658137024d0bce17982d280e701d403981e28057038c025802a80f30c0c2e380790a59305601a822103bd304e1d483ea98232ddc607c0a515e12aee4c58aba90d705dc29c40658836019420848698c4218c4347473b9d763b5460687231dfa1cec788873f1e4627c479a875116ca21ac4344c0d9daa28921efcb8312fe0f7a605cb7700a622125aeca4b16b927ae7868f250e8e27c43a88759083e27ac21386ff0b163e847c98ae716ca3cd43b186091e31240e70f84810c16240a602cb7700a6046a4d0c92903ce000c282499f9706213459e868483eb07d44d0899f04d5300e26e8a650f4a1422451c8a316f130061298c1f11fd2ffe46f884905b21e5c44a4bfb9c3a379c36a4bf790662a225fac5191f19042676d8edd0212256a5f7c1650a112fb60bf81830fe12fa651b8b76938f271c2d18be780f214da5f2c5cf0d4d2f8e2d185388f9b2dec42687cc97371b345cd4be18132119a5efc93914361b725eec8c711ae1a225eccab915b62ad25ebc843108e0b62280cedb0a023b725eac7831136205c34f4bd196fe16c40298378979f1e6c34c4bcd9272087a5e5c735064526b641c89ac87c716c41f14b99814a) (ReplayFast.packedGroup 6 0x11c420f890d084e18cc2c18f9f1f1e3e0458b8cd30dde185c1ca8cec818303044774d0b8b662df45bc8bc2992f3c347814c5f9272291c383495d944a0c2c5bf8f1919d6257464a8617072a301c416439388f20e4c6e04bc3957e24e41f887070f9e1e8c28d4af389d617f256bcd3f1a7a342c0a249d5893a347a295cf7d084233aa294c941127e2d8a07dc5230a5203ec295894716fd14ae5bd80fb045a14a429585190a4616cc5be8a1b13aa0a8c56b893919ae284c28884250ba2254a56bc7fb1a1a03841d5819f02b527565be893914361b745bb49478c422dec11686610922317c5ba80d9050f353c51e828681f714a43108b7913aa0ee407d84930822029c5ba894716fd287648889e91275251e3ce8b7b01ca19846b1894716e61fea143c8e71aa903ee5bb8b7f16f6275433083b90a52148c3108b790922268c208879d11d6029c5008b410bfa17cc079884f046608d43c78ca901ce355423080fb0182183c5ba8287005e333403f814e93ab2dfc78c8b791bce37f46cd831f063a1c546498df50e2e38a418d8e090c16387c71a836d071a3cf456b8b771a520c4c5d48bef1be228cc718835d14c627542d88af30b663ea44d68fd516fa3ac466b8ebb1efa303476a830b0e463c0c39e8f111e461d1c4f88f7d1b5a38a46cd8b751a2e269c50b86d50dd6164c4168a1d192a24a454f876313ea2d946628ae719a6325a288c5111786142a64bcc3707112bce49c8b7c93ab27545bf4a5784360b6a4eacb7916f62f6c324810d1c52366c18f831d1926379c6fa8dfd1c12182c70f8e3506da2b5c694831317522fbc6f88a331c620d745318b770e2a1c5c18d838d0a52146429186210b6616c42cd849d1a3e1e745ba828b0196275449c8b7c93ab2df46a18cd713aa2dec4d685230b66335c7818f7d1436350c5bb89a701960a2c2d8879d0b363f545ed810d1a523cf43058dfd0a3238a478c8fa90dfa074419486d50dd6164c75e8c0d1daa0c2c391873d1e223c8c3a389f114ae29e45008b7311b623b41f687d1155a2b0c55c85e51439295e3108b7b0c6e2acc3e884dd07b2144414d87d70ba231a4355842d15c527564ea8a5514ae0c346af8aad055a13741f685111aaa18041b98af293ab335c3108b7b0c6e2acc5c88aed0fa21f1c26e8ba307b2144454085d113a92bce3a6845e93ab27545b94ad796f220dc28c852315ae286c5be4ad78dba25045b8847b106a2d7457987c7179e137464b471d8e0227bc52144fb8fae13ea0b8c58d0c0605c233cc2a7050905c623682930cf103d6419871c81db06540b840d3826604d46a883b08167124431383b916ee03340528b9915ae02cc1ba8125026604d41d8816301da034c3a68c6901ea142a6b4c74d064d1c76394871c9acf1c343b74d65851600bc0a58c229ac7213c69a84c29ac311ec31b4d5f85b2062c5cf4d5d8cc21a0c58e8b8299ff20b46628cfe969b2e0c58e8ca0928f2d345a08d5c84ab065c12a89469abb2e0c1dc854c9ab70ba40844ab18da2224a243c4870e3528fe55f8a3f15610e4e6cd8392999b2dec13c83d901aa167a55ecabd16ed332e6658b7688e72bbc2394c79832a33323c4c2af024101be5c183b918f21e24118806e9ab32e0c11686610a992af605282af157935560cf81a31aaa2bba431c86310ca1aaa2f0c8e10bc1355e2218f9299ff32547898cd31e462c5c3a387631f0227c45b28f8f0ea233fa603c59319da25b437544c3846a08cc2cf84c31aa9141e2868c070a0d35561d48cd89aa7000413d4d5182c603b2354cb7b019630d233ec67d0d51353e5bd80d90b5535367678d109623352c0668b109a97033c06c8658995732ac5bb4d498b66291c3e586369a8f2afc6a189390e6a1cdc6a2c51b1565350e50d8939141534062498d009a833cac7968d3b885a10d45c64d39904a053a5d6c169175934de0a381429a6b0ccc4ed439388f22c841c98dbe98573b6c1cc810906d630aa699c8c310113226181804312e630cc6444d31862234be18686368a2b14542898d2d8a821d2a28fc4930a3d29fe79a8f0d16ca3c7c2be8b1f14fd34ae71a836c8a3f188428f8d1f099d296e31082d50752296a692cdc917dd313e5568c4f1551348e0cf8c2698c30d046304b979706291c5cb4d2196f61b745058b77019e0a8c1ec4d1f8782340268ec09b086e104a68dc3030682258c6304d198b76370262fc3c118bd34565b188378dfa20da689c3a916c20b52688cee51929343e5c18b1d108e1a0a686c0cf1799342e17482049a132ddc49383b119a1114621284511425341e50d86dc9a0b3c642f58f031faa3c443ac8f23083e3cd41c38b6506b22b9c30c842693cb00f434a4837906e2792681cf2b1e5a328c21a842d0435340605084108ab315647ce4cff95ce3e7c7c985831f42162c63d4cfd91361a7a67dc4791be533e631b8c03155925b623c86d48e9f3b6c76e874f12da2e3a2fccf2b1e5a24a42fc4cf78b0633d631984268bf327bc2fc43dd861a0f72679c6d5176933c67728c951e190e5676d83951db933be4168c9499db36fc6e089f505ce0712648cdf31921281e5738fd5140d32466fe8a331c0a3242675cf191e26337a674cf0d1f02339e78f8b1e99cb38c41ae4ce388f237cc702474b883601943a54ce185fa104266fcf230e8e1d8c4f88b650ea22b9c503cf931f42)))) (q (q (ReplayFast.packedGroup 6 0x2ddc2108d291efa1cdc39a862f1e3216cc7d48b7f1d8e16c46228ed31b5a1c8c5128f030f960c2c2268f110c6e3c8c58383110e8e3e3457b8fd513e214ac3a88c95105a164c375860511a205a479a8d0516ca09de57387688487218431941f78f4a12d45b640f7811a18bc02b85b316fa350c50d89391a8e033c39888b70e6a1cdc5098b770c6e2ab425d831116ea109405282a309ba13645c1828b13ee009c399822d00f60f041df85d101df2bbc326408d811a2dfa047c135011d023602b85b10f9636b407784211efa02346cd831f063a1c546498de71bea1c5c6fe8e0916f2182c70f871f06b62ea45f78df1146638dc1b6838d1a2e2dd479e8f190b663ea47638b7d1a8624e431b87310e6a1cdc55684bb160e2ddc694831109ba13647c689a716423f5436a86e906ba3c0c5318ed30e462894226830b10da3c4464a8f23105a1d1c2c989f10c6a1da44688bac81df015c2d98d4716f902366cd831f063a1c546498de71bea1c5c6fe8e0916f2182c70f871f00ae0d6c5d48bef1be228cc71b836d071a345c5ba85b3011a389c718835d14c62df46a18d470e622ddc69489a716421b5437585931d7a303476a830b0e461cf4713860b1b361cc46948b210daa1bac2c987370e6a3cf42d98fa90f9618dc58383111f1a3f54295882d1929023602b827704d2366c18f831d0e2a324c6f38df50e2e37f47048b790c16387c38f835b17522fbc6f88a331c6e0db41c68d1716ea3cf42d98fa90f962df46a18a1b1272351c1f886370e621cd4583873708a212ec7be84dd16ee34a44fb8f8d0622108426c89a716423f5436a86e906ba3c0c5318b7f1d8e042476987271dd211341858eb1011a33aa047c4b518d201ea046cebb1a9901663e58cae80af16cc0468b7516fa015c02c8ba70fa22dec0cf81a30c6e1e940608b7e80b301645bf40858c16386a02cc30316f202145be8057011a18bc5c18b7b1436112c22d8457183a3114051805916ee1e3c57780570b662de40428b7d07c22dec5ba80d9051602345c18b1d01de297404740ef9706286c225862f06063074051805916ea03646ae8d0f0c6e20ec1868c2712163594060405996ea03643d287a71aba0b846b2890b17ad015e5be8b7b16ea0a2c046862f010a2e0c2d98bdf1a1a286c49c8c5f16ee284c05282a3084a048409389f7004e04d4099850500ae1e9425d87d11869015e2888243021a015c2ce8197050618f40fb88dd0602104a02bc055051616cc08680f70cce19bc02c834d00ae0434181859b03ee104a02bc0570b72068c01780ef029d090e49c862f16f611ac3fd87d103462374554830114a6090c29841f781ee03ce0798b8c81f707dc4d940c18c5e0c0c2488d1b065a3182046c08517062de441c83df14ba0f845bd8b7d14362dd449c80db1bce37f41ad8e2917522fbc6f88a331c620d7459a84211efa182c6cd831f063a324c6fa8e091c3e38d41b68a6305161c5438b831b071a2d347c68c57163a3f4c78c85b316fe3b1c18185b11da61c8c512830b0e7a03042488287088e3ac40468939143620dc4d5830d007a2ab40a5894d184502365bb808d025e347407d8b36850f2dfc5c18fd31bfa182c5a68f8d06b62ea45f78df1146638c41ae8f7d0842366c18f831d192637d47048e1f1c6a0db45318ec71da6289418587150e2e0c6c1c687230e7a0304248830310720f7c52e83e112722c743428b3d18ae3c644d1841100ca029c758808d106e26ac475830d1a6218b455686cd15862ae44a6880d09de24ea07dc3e9148503065ba8fa91e7a2f7c6758b771a5232544d3882d065233ca056c28b032e129c49340ab9b7e37044fa821d085210bc307408f889624e45ba883713560c3401e83f1029625343b0408d9b360c7c18e8715192637d438b831b1c12387c71a836d071a298c7638ed30e462894185873d1b5a2dfc68b8b751f522ddc69489a706521b543758593105a1bb464a8f131e461d1c3b1838b0dca2b9c0748cd30dde33141ca89f4810b030404284b516fe0c0c4a3408581822dfc1dc862116f616cc18185b10b5a12444d1806508222df414380a716f619841dc862116f212d45ba80d9051624e407d884f046608d43c78d131aaa34d40178ccd015202ac056808f056e023404282b481f723ac1d785f30fce20e441b8a1d15520c4457d872f0d8e03ea143cb7701ca3404143851f1a6a2dd2143cb751a6a0a1c427878f0b3d0a1e5bd8661050d18ce6348510810b021408240fb8da22242060cb7d16f603041168b790b662dfc07d863316fa24e450d86dc8c672ddc15187fb01962dd207dc3031272286c31084b51786350c36e8a13019e2ddc21280a5054631142098af1004e174403585050a21030668584211efa2df449c8a1b1b360c7c18e87151926379c6fa87171c520c6c5bc860b1bfa382470f8e3506da0e3479e80fb1f1a3c647d48b7f1d8e16c46d68b751a2e0d6c5d48bef1be228cc718835d14c63b4c3918a2506161cf43198b7b16ea0a2c5bf85ad0b6212d479e86211c52192436e8a1301b62ddc6948425134e0ca436a86eb0b2620b464a852b1faa17542f5851115c6150428a8549008e00d407f80c1064d18ce319893914361b72319cb771a52269c1948eb10daa1bac2c9882d19fe1bb464a88d1120e3c4c0f38f230e7e1d8c4f88b650ea22b9c7c98fa10b16) (q (ReplayFast.packedGroup 6 0x37c5bb45e18bc22dea2f1c5e316f5219e6508b82906f08b4637482d97262dea37ac1550de91fe60088b608f7712cc0cd857f12d11e3e4c088368edf131463c41718c8e05c20e3c83516b906f60de81c68eaf2fdc5bd44f5930a13d21a5c30506950d2602a83488e5f334c5c041d3831a074a38ac47b05b22d8c283883502ca2f3a375c035026208340228070884f11ec21346e992722c1c39b8735160a109a077c22d01dd1b965bb874d199e2e32258c9e10961155609981350e9a034c63485550a211b7e3e5863488672ddc3a684328d532ddc0988ab68d3b027c16a42498d921fe2109c24904251a5e1f4869c85e30bc4169466f87620c9a0ccc199032a0b522acc5591f3502365a588df0119199e46f864d9066231231ecb45196518d646f88330cb118ce70d8c8a81e303c45bb4619845a0a8c2e945b996ee033c2c9ca1b145e283a2c4c6a3188e1a5a2b4ca2f198d147e5bd87d10a2f0c341ec871116e514366608bec89430dc41b9812083a324e454b8b7b01960a2c6a1863917222bb43e881d303a21aa41ec82ad080d109e6318a9705b10d7623c866c869b2c5c1a6435396f60a8c11687fa856f286c49c8a12856b28bc4ce8a0e84c73c3479286f31e6a3cc45b28b1715ce3e047c98f8f1f4207267cf858b0b0631ea059cb4b0e2623ac046c79d1401015e02b85b116fd015e02b80b317062de45b6808d14be29743e5884111be2b2432c416b87d2040c097814b14c2070c0e48954811b02341818b7e811b16cc5bc8057011a2df45ba80b317062db43d28d49056a0eec1db82b716ee05ac1db83bb01362dfc577828b0f9634d416a8161006e137449c8aac82d7015c46f808d056a0edc1dd8b750b662df40598b8316f22db415b8b7706ba023415a83b707762bbc5ba828b0b66015c5be80b317062de45b68d4917f20adc5bb80cd0f96297c52987a510822c74482816102d61bf46318aad09ba098a0b5ca431a3a12841a9850502d60b6a1aec3411a6a2dfa131c0370a1a27dc28b826302b505ae0b58530856f297c52e8b79108216241458aef1ace0ada1a9c003006a13e40a78569137d0ade4b887cb14be318c1888aad05c21b3426e82d50f76058401e81dc856b0ad42d88b7e856b0ad41818b7e856b2df402b80b317062de45b685b30f9624e45568841163a241404682b516ee124c5cc86df0822029c46f862d163a1c743e58a5f14ba2b2450e832b05ba284418842b592722dfc5bc8b8310822db44b888e315722b0c3e58b1d120a16cc24889a30822029c3b783110d9a0c3c60c821512a225344cf84ef08e904e615a8c4e8167015c5bc8833016616c45bf40b3811a04e45bb83b9016631145bf40b380ae2df404684b50b661f2c0598b7902722ddc31b8afb11be23fc15b830316fd0ade46f87cb0c6e2bec58e84930772188436f8411014e28044488c33113a000c16e8a1c816702cc2d88b7e81673f5404683b9096a18841a985f316fe3c0c0468b75056e0d4c0b883b916fa24e409c8d290626366c6d6859100ae1f2c18f831d0e2a324c6f38df50e2e2ea45f78df118fa1c7c5bb89a709263df425a862116f23c642d98fa9060616b44d180b31ac601942088dfd1466389c05580a70c16237c71b8e311d6211e41b6835d0e4220ac75d86d5181a3b54375830b0e46164c39e8f111e4620b43a38c950ec60e2c213876915ce03a428f8cd28b4f29f453c8a008a3f345c19044278f3a280453c8aa886a7015c046813916ea0adc5be8de716f22dfc6cd831f063a1c546498df50e2e34a41898ba917de37c463e871f0cc2389c71a836d071a16cc3e586370c8e04346d68b77134e124c2108f7d077212d43108f191f520c0c4d180b300ca37f451980ab0c16237c7188eb113fa0d744158ebb1a2e303476a835306420c2c391882d0e7a32547898cd31e461d1c3b1838b01d22b9c3a98759083e0e1c1ac8b07084e3e3430c4139827216c45bf442989c213a40f0c1e31742078209cc51f011a10a45be893900ae2de42d988e302721bf460d85a70c662ab431b8ac31572297457d897106220d44366830f118e25444a684750b722dfa319c3b90c42356434045a796f2015c0468b7d0852147c09c8c1b0dfa1c0447183b9127216cc3198aad0c6e297457d897106220d443fa86cd061e1b1c42d8951129a0b744488b89014e169c4f484748c67015c0468b750852147c5bf84b50b6612441dc86210be6238c6a5868104da213c6448ca88273238c49c84b516f216cc09c8b1d155a18dc5618ab915f625c452288c7148616e45bf413982720ee43108d590d0116e61dc86211346279c4f68867171d1676248891c82730ee449c862116f2359c09c8aad0c6e0c444b886cd061e25444a68c228273238c5bc86d90fae290c09c8b7e8a572ea45f74139860612444d184110e3a27a4053825305ba000c36581388a3f1f2c02b4429811a10a4330868088531f2c02b435b9dce32521a6cf8108861d5a15bcb7d00ae16cc49c87cb189d0ad655f87d30faa318c6a24283855a1a2207bc3b1165d023602b8b7916fa350c39a8737050e379c5bc805701ee0d6c5d48bef1be2345c6cd8b7d1a861cc46948b7516ee269c590866d0b66351c0fb831f063a1c546498df50e2e389c18d8c7d1c6a0db41c6808d1e7a182c70d8e3106ba298c141428797060c445b642838e62) (ReplayFast.packedGroup 6 0xd5a312c7af1155185e60f88948bab001c5c741019d7a0404758418d99aa06321c7c8330da217ea079c66d0109031606280f2821b2ddc063810c86c70d8c1c745d396322aea2e4c895183e1fd22c1cebb0acf28cc67245639a7e081469e45279042208c5c745239d6232ea289c5270a4617ca241c28b032e19e2239c3130b210f16774894c81cf2dec1e283c701ce11ca23fc3b908fd11465bd8197147107367698ee906161cfc228418d831a2df42d987cb1272313a0c6c04116ea2df45bf85b3031a2dec06c81cd16f216ac4278939189e12d438387cf12aa292413d8d1513b62dda0e6c7d10c6e313c3d28a4b1286318c5bf82e312aa2bba0c6cd43143624e46278707031a146c0e68b790fd512062cf85d2829b34fc0a68d3c88ff18842f944519d9e25346888f2314fd10b65bc8de70c1633ca1cac437085a295a14ec90b03a501062b38040843b1ebc2f140bf817e0bdc20941d58ace0102086c0a1025103e64a88cde808301045bf40d39e4a3cd2041c0450a0901060698b7d01f22de42d987cb0c6e198431a804114ba297c564404181a61f2c07c866116f220cc2f081d501a616c43e585b3053a2ab426e8b79106603e433088df0d120a5402b8b7d16ea2c4431b859b17d62ff425a810d16ee125c047808317d61444601851302c201041f542039b7e08746e041018b1e0d6c76386ec810720cc33088df0d120a5431a8b7516222ff432384b508b6112c50d82d30e7203fc08082030a0a00bc1f4808309f60b5448582e5159101065ba845b08960b4c07f8101005e010214ec93916f9080e5bb85110fae172430088c30e9a202440880550366049431240f983aa3ac45be80d300ae16cc0868d9b063e0c740058d430e622ddc6948b751a2e2dfc76389a7034e31b42d8859b1642251c6fb8df30f961c5c705848107e21c845bc8de709ba19b4047808506da20ac76987230f960fc455c84dd158624e45bc8a1b142628b45148d43019e12d4419888306d60a7407c8a1b1272284c5168a290f962de41f88ac31572220c46f88331a861cd439b863706223b1c3748f8d08a23cf475886091f520e54067873104d222b419385fb00aa080c10a880d15921394485893a872b389c3328ce50ce23aec512847f1d9e0c2c24189ab0732344214ec10307d20a7446385cf0d550dae5168a2916f2220c4198b23183630041e741d596fa034c3e585b3157e0fc2047c12f026604c404741d3943624ec0e8cc1b0d61034e0698b7e839f34646df40d396f22dec3308b7d143624e436e8057142610945bb85b3096a350c067859b0c9204340e98b750516034c1518d210fa22ab426e84d9137e144428387d70c02073c0ea81c31a41073e3a6810501fe0fa44dd8ba481a73ac47148d9b063e0c742d88dad1b6a2dec3308b7d143624e436e8d29062616444a38df716ee2dd44d383291be6382c2408d2b1056002c38b841f00ae284c7638ed30e4616cc32484b516f2074c30584251a86033c79e86091f5237f46488ce51d762894767830b1bce1b545da86ed06b6034c37e81cf17ea14443eb89bb1485073e4d585d50a22150461586ef1efa2dec3308f3d12a21d044f884211e1e3c9479a8b6515ce1d4c7c98fa10b1611c41c3835919ea160c7cf8f8f1f022c5c79886f31e05034e08680570b662dec33086490b622df449c84b516f2074c7be8f3d0c123ac47148d9b063e0c746d68db514361b7469483130b22251c6fb8b7716ea269c1948df31c161204695882b00161c5c20f8a131d8e3b4c3918c9119ca28941858ebb1d9e182c6fe8de70daa2ed4376835b12a21d044f88d17084210946a180cf039e3b6c76e8617072a0dac6768cc51e1e3c9479a8b6515ce1d4c0e887cf03162ab426e84d901a6042422f82e70ac5073e02b85b316f619842d88b7d127212d45bc81d31efa3cf43048eb11c52366c18f831d1b5a36d450d86dd1a520c4c2c889471bee2ddc5ba89a7065237cc70584811a5620ac0058717083e284c7638ed30e4632446728a2506163aec767860b1bfa379c36a8bb50dda0d6c4a8874113e20a2c68b8421145a28a46a180cf0dde3c3c7928f3516ca2b9c3a981d10f9e062c556863715862ae444181cf1f1a2fd45a5835714e6144446d87d713761ae41e741cf96f6198449c84b5155a137426c8f7d1e7a25443a089f108423c9479a8b6515ce1d4c6f3860b1c523ea46cd89ab1f26175458e88391f42144467c858b0a7e059423886c3070e0ecc1ac81cf19ea36fc2c1836f134926fe5bb85491509269663a8f9e92d3301c37641d3943624e46a187f30e0e2cac55f8915189e071c524869503a626943c283b516d1074650d89390dba2ddc79e86091f522d5c4b48f8d08f607424d5c4211efa25444b4874119491d1657783d88e5723ac3a2872b133a1e5c5cf498f9686263a4cfcdbf038a37024b4c4211faa1d641c383590dfe162c7d08f9315ce2d9479a8f251e1a3c0a4aac3c512c5003e009800f15391cf600b8013175d1c7e49a817917450e3638f838c86370c6c1c647218e3e1c8220fc31b0e410e1e20f838686c7107c1b1430b86161cf24a8c30b1e2525361858f10869f0d3c649431d863a324a1b6ce3706d9251e6e58bee81eb03d45bd490d8f4a2eda47fcb7113551e365eb878c8f1720ec3c546358c6a2dea38ec71d170121b650e8b8081bf))) (q (q (ReplayFast.packedGroup 6 0x1f7c3b48ae716ca0e4c79a4123896a2dec5bb812311a604d41214387870e276c1e343939e4a3c34781438796f616ac13d823307521fe21b5c0570b462dfa1accdfd08590ad679886cf153e25a437742639946340c01a81da8463071434f422191961a220e1c7091129062e5bb8d27072503a61c3835880f724e4556405f9be2160a02dcb7d19aa015c074836b16f60ddc0c684b516f2182c6fe8d9b063e0c746f38df51c12387c6d68db518d616444a38df114660db47148ce514c60a2c50d8b7f0b3616b40058719071a3cf47d480410316016c0c58cd500ae03a41b58b7b06ee06345bc860b1bfa366c18f831d1bce37d47048e1f1b5a36d46358591128e37c4519836d1c523394531828b1272286c5bf859b0b5a002c38c838d1f5201041b8837301160f1c047807b0dba30e4094805f15dd01ee5bd837706e20dcc2cd85ad011e117c7be8f3d0c123c0c1b08edb0e4a11347638ed3144a25343a089f10516286c25a8de716f210847ea83fd00f6117c5bd84b510ae16ac51e81a3075501ee1e483b50fae306c64c84770a221fc464d883b17ea1c2c44a8eb10f2e1cec15a840d0251016e1e3808f13b601ec2f88c390bb60efc51e850905aa070c02d810480f7166c2d6808f1efa18247818ec71da61c8c2268a25129a1d044f88b7b051638a425a8b790c16379c6fe8fd500f63df43048ec71da61c8c2268a25129a1d044f88e290c1637f425a890707fa11e415688eb0daa119c3fd8bb5081a176475e85110a320e9203dc1911e1a04045da86d508f236fc6e088d104420f243eb8c1b00f60b9c3f84191896a3df47928f3516ca2b9c0c88a3d0755062e7818cd500ae03a41b58b7b06ee063425a8b790c1637f46cd831f063a379c6fa8e091c3e36b46da8c6b0b22251c6f88a3306da38a46728a63051624e450d8b7f00161c641c68f3d0c1216cc7d48f7d008208c40c58041031a335425a8b7904623c0c02b80e906d62dec1bb860b1bfa366c18f831d1bce37d47048e1f1b5a36d46358591128e37c4519836d1c523394531828b1272286c5bf859b0b5a002c38c838d1e7a10843048fa91efa0dc41b983611d8e3b6c76987271dd211344a6874113e20f1c4d3808f08be109c36e8839135a34a42e48f8d0792345c3a889070ab63314080826283171fe47638ed30e462894226894d0e8227c41e389db0b3e09ec3f3867f15de0ab41718427056e2f3441c8b43155a28a45168b570b922b0c55c818b1106203444884e5014e1a5c52144279e062dec25a8fd507fa0f2442b86210be50ff6714860b1bfa182448384790daa2ed40808f0d1e4a3cd45b28ae70ed222f45a5879d0f9e1f1c28f8159084d0f1e5ef8b7686ef032c2dc436b99aa03a449c8a1b031a12d45bc860b1bfa366c18f831d1bce37d47048e1f00161c646d68db500ae31ac2c889471be228cc1b6838d1e7a10842d98fa91a861f2c4d28a1d14261cd437487371a2e2ab45bb8d291d8e3e345ab8ac31572269c1948fd506d61b546458a631da61c8c512830b144a36b47be8f0307922534483855b020227aa0c8c4b50be228e20b5cfd50a261da2074cb7d01d22dec06c828b031a33545bc805700822dfc2d6859b06ee166c2d68b7b01b20a2c0b884b516f22fc4199837306c20cb44278455089209ec2fa87e70cfe0ab40b587910b9220e42a686311402029c3898129011e2dda0b5c2ad14360a2c25a8b790b660f240c8872b16ee0a6c0b58555048612c4521437786ee12d44aa8b7b01b20a2c1e3844715de353c45585d9005e010c033807a86ef04fc33f82ad0ebe0ddc5bb889b0f221c4c1fe8a01169e15321bbccd50b3616b450d8b7b01b20a2c0c684b516f216cc02b804104620f2409f8d4f0fce19fc3af82ad16ee064406c828b02e212d43898a2f0d961cac1bb86728ebf05c425a870706ef118c14d8242827f12d44aa859b0b5a2dec06c8171046a167c577897311fa0ddc121813f17811cae3898a2f0d961d7c339872b02d6242c3b048fd96f60364145827d115601fc47e4a398bb23f5428885190ed103a65be893919aa1f2c2d98aad15722b0c02b8a1d1a522ddc31b8a1b0082063425a8b7916fe269446f88331f523df47818a570c122de43058dfd1b360c7c18e8de71bea382470f8dad1b6a0c4c2c889471be228cc1b689a70f96237c19486d51916298c7638ed3144a25344d2817b117a241c07487cb14ba297c564887f04922d5a074c50116f2182c6fe8d9b063e0c746f38df51c12387c00587191b6a0c4c2c889471be228cc1b6838d0e4e11343a084790daa322c4d384b508fe3ac46b18ebb1c4e3b3c68b8d1106423c343798f251e6e0e2c4d38b790c16379c6fe84b51b363f5423f87691ac62b9c7138a3901d1295e1da83c903a6306c1b5890b0fe2326c6638ac90e161e5c44a4a399a2e0dbc7984a1d8e6215a2507c09b025127862cf84828d872de444d88350ef61b0a4dfc86d0e3a0b724d5c83b108217ca2facb1d0be9269646f88330b9124966518d03124908c63eb8b1d1709020611883e901011a8e0c786a291572dec2cf8d4e9047182c64548218e0232e23f5c8f504d611d21cac43107291f2679880e88907032c2414707819a2ce2358cb7b034a2e9a33cca631da519c679980e88ccb356c2804647846202022e4c791113617222bcc4d30af10d5e46f87c90d9a) (ReplayFast.packedGroup 6 0x62c4bf8beb13062df41f88939157e13745618ab9006e2de43058dfd1b360c7c18e8de71bea382470f800b0e3236b46da805f16fe168c6358591128e37c4519836d071a3ac4415805b02fe260c4ba862117d62df43e585b300a20fc455f84b509ba13640e6872508423df431b88df03163cf44bf8fd51e323ea4571849d0822019405385a71f1a3b1c7698ee9061603e46888ecf1d7633946458e270daa19240558478806f2ddc340873104ea09742fe80eb084a28c45288a2b00ca029c4418037112222542748a82831b14a4627418b940a27f2080c8df052a1a22028c05b02fe260c0c680510c420642028c05b12ea05fc6cd831f1b5a36d402d805f031a2dfc18e8de71bea3ac46fe800b16f2182c38c8e091c3e1c8412f8b771a4e0c4c2c882b50c42260c25a86d90c063c0c2a684211efa3c644a38df114660db441585a30f9616b45f58fd516fa16cc4be898100f61a0439884dd16ea345c136825909b2062c49286d51916040479e89fb092206fc42784110b3e029c028897282033aec7d4873b074a0d5c08042b58b461f2c5be85b3157e01ea12fc25f12ea016a12fc5b300be237c5bf85a30f96016c0bf898317d612743108411014e094c0328ae31e323ac46fe8d9b063e0c740058b790c161c646f38df51c12387c3908fa9031a3f545be8dad1b6a01ec49c8abf09ba18dc5ba84bb1efa2e1426c85a718d617cc210860302d23e342c88f030156251c23c8bfb0daa0db4645882b0e763cf45028d630c69075e02e841083ab0014368418d92fe016a0bfc05b12fe2e0a0b5c10905ce1402087c46310c1017e7588b7d00b6043c0b58b031faa260c0eb883b1c522dec2d98d9b063e36b46da8dfd063a002c4ba897d1e3218840c68fa9061a24e45bf8ec717d6064433083f1096a313c79e84dd1efa13645bc8de70c1637d478187191c12107c70f8d2b10563b4c391844d039a3ba44a68f230e8e27c402f8c6b0b21017e3058dfd128e017c0bf4191907615320c6cc090cbe17ca0b5c05b12fe2e0a087cb7d00b606444c18d9b063e36b46da8c6b0b22251c6fe831d1bee3824481800b0e2e38a4695838d16f616cc758882b02d6197c3308fa9021e3cf47ea897512fa260449c8f19061a12d46278aad0c423df426e8b791bce13643058df11e0628cc6728ebb181a3b544a687231e4611343a389f116fe3b1c5f581cd02fd05ae02d819116ea16cc0c68b7f0b46043c25a816a839b3b6c084836900c905fe7678d111e1a1d8c78f8b6502fe0d320b5c5a316f6260c2d9847f02d6097a0bfc2b51e6206140bf81e6831b38a46cd831f1b5a36d46358591128e37f418e8df71c12240c6958eb1105606440058717071a016c79e8ec71da61c8c49c84b516fe168c7d48ec71da62fac4ba862112fe3f5478c898112fa3ac44c18e2916f616cc6fe85fd0be62de46f3860b1be228cc6728ebb144a3b3c18581d512fe260c2fe87d70be626044be830d1f523f544ba8f19143628fc3f9818d19b20d8476d8f03039a3cb40f3899b0f0907567be84210c0625747818101129a0b8479184c30e8e0dc41b089f100ca106c76d80ab1a2211e43b1835916ca1bb457386ef07121cbc61b419180b625fc5c1418d910e0d520b5ca0312fa26041868c4e827f0ab43b287fa821f261c4c28aff1a5d04061868f8d17ea11ec66e871480b72df466a816b031a07542d9810106d62dd402d81910b0e137409f8b7b01b20a2c49c85b3155a048c3e887e710a230e413e8b79021e1fa45bb8b7f109e1d7a09fc1d506522dec11a8b7501b20a2c0b58171096a07545bf813f16f607542ec825f16fd04fe2d681bf109e14442cf8aef027e00bc47e8447028603fa194c4b508fd097e427813e839328b45a488ed0d1906fe1968954831b0dac5af8b7882d7063459a410196ea16cc1b58101032205ac5c1419199aa016c26e87cb00f62df20b5c84d168632045bc412395662ab43e7831082030404020836b16be2de2080cb7b0b660dac6cd831f1b5a36d40918b7b051638a42d98f3d06d618246cd831f1b5a36d46fe831d0016064466a818d00b63ea47be85870b1a13746358421096a2df4758859117be24e41bb894716ee34a45598aad1bee2dfc76389a71602294c52e87d11c121c5c2d68f8d061a345c194827d11a6240c20f871117f60ab45bc8de706b2090c69583e719ca182c75e81010dda0e6441587ef181a254439286ef1b820c2c78787411e4a0dbc4f88f351e621d445b28b1702d506461b58b5f16f1048e5c18cd5031a016c7d484dd18d62df42c8893906ee251c556812310761f9a0b5cae71f023e4c7c7894f0391048e7588e291bfa366c18f831d1bee38244818d2b1056002c38b841f1d8e3b4c3918b7f16f62df41bb858d0b0e3df479e86090246068c0cf81bf1b7e11e45fd8ce5144a0d6418581010dda25443a089f1070e2dec0d185ad170612d47ea8f7d06c20dc41b98edb0dde3c3c79281911e6a31fc5b28ae70ed205ac3ef825f1ad22dda1c3cb83096a0ea465441239c5237f46cd831f063a37dc70489031a5620ac0058717083e3b1c769872316fe2dec1bb8b831e7a18245bc8de71be228cc6728ebb144a3b3c185838716f60a2c13e82ad0b5a2e0c7ea8f7d06c20dc41b98edb1a2225443a089f102463f547be80a7080e1da45738b651e6a3c9464b41238246)) (q (ReplayFast.packedGroup 6 0x37cc2de808516f1176e5c1897f0d05175641f867a8ba72b0455545c196ee125c0728c0a8b73279c69d89ed0ba916363c088ae8b071814411458196ee04bc668457b96ee027c3c4455596ee34a44d38a768a432dfc1bd8bf30701147e584897f0c421b62285cb8113021e8a27ec39b0d3511be2378b7489cb131c56944d390661de211cc23b047204821b6c0a70e920482140cb831316148209dc7a7094504365bd82a311ba1fea044cb770a0a2184022829f02760c9a043c57f13ad00ae5bc802b0f4a12f4144402b85022de41988b7d16ea250c50d810d0dba282c464858500560e940678833010e242c23b87bf051e10344198b7700a6109404480a70f3a237c260888b059614a2086c281130225f43d58b79119220cc33380878e62021c3988b7700a61cd406787ab1592022417284fc810f12745bb402b85020cc45be8b7916ea250c269821f12fe210439883a516ee1094029810d05020cc45be894309a6087c3988b770b5215541408b7d0662250c269821f019e2de45ba897f074a10943988b7700a616a439b873510821614464802b06da28a4516851f0a5217ec0b28087050623e409784e50a0a0dbc2e6850a8aab003c2a9410d990218c41b789c9094e05cc08645538c420c0c4ea8644810f28b43ed808689a70a041988b7d16ea286c4a185a91706134c1d286dd084a2ddc02980790b8e003c29f810d8c8a0ec408645299106259c18c451f906623245be8a1b08ee242c4888ac90efa0e3c2fd86bf11062b2c40544d396f2232414085a912ea25f44c087ab001e1884181864513aa2ddc39884d28a332df456780aa816b02d41bd44fd81421912272c12f07620e7c17c837a891f188c1f5428189ca2de414087a505110a062728b8316f20a044bf825685032df427e84e517062de442088c90b522dd41408b7909fa2baa140cb7700a61ed424e8cb7014e25fc0a488050c620dbc28c80cb019a123c140451996ee2a1c19381310762144e282850985f214da27ecb75019e13945c18b791082232464087310c622ddc1b784a7093a0ec43df8282809f1244024804f06821d2a057cb77064e02bc1d8439f873e256a21cca1b090a1b72057c0af08710226442808889030a9c240428396ee014c21e8283064d02be057837889cb2de4272865f0ead139625e87ec89a7238432644cb8e622baa028c3b700a1130e226873e8977109424b80ea89630acc328446583361dcc103440992ea11e21f3c6fd0b010a6614c8852810f2df450d8b791452126c5bc883311922df43d5890b03821a5404386a4874b250c5138a12870f2c741e4436188ca2df21abc2b30dc9059e3c1838e805716a432b802b1706059c4a1833116fa25fc50d821f0dba284c23b8b75019e1cdc39a8b77084a014c1b8884d08120c0c259894906f60ec41cf8c3116150a265c1884107bd095e5c18841036b2c741ab41ad8c5e0c0c43541678f7e059c2d48b77093a014c181837882cf00ac5c1884d11c20d0c4648b7882bf06c4331857482932e0c42084ca81130a0c090402b8f7e00aa043c7d90bf60e3c4b3888280572de4464802b01122dd441983350b52021c5bb8053093a05243ab80cb054e301460580a10c8a057c1b883b082bf057c0b3873c82932ddc0d681b5055a028465b408790661cc447088c4805700ac32f875716f100ae25e802b16f2232404385a900562de441987310f7e232425884f316fa350c5e68cad0f16260c5b5408796ee12741c3814910662ddc24e80530f7e23240d682ad010e028465b8b74810f16a40da808706f105265bb849d00a6195c2d4857509ba2df450d8149132e0d820d6c1b10d1100ae25e849107722de446486570b521efc01585a916f223241dc88330e6212c4248857716ea0d543c588c1033613f4144825712c20e645e0402b96ee014c1c383a5106623240d88cad035a06c45bb80530f7e12444fc8689055a037c01543a58b3215d426e857b09e62dd438380cd08c6265c1d289ad0c261b6430f86e4870f2ddc02985a90b8e252431084e317620f9c2ba81f9019e0e1c5ba44b18aea06c4656449b8e6a21fa23cca2f0e6218fa1dacf8d0842252a0e8c3c9076a0742213c4e70a6d0d861d28d431992109a0dac1b506c111de45c8b7c8893154c34d402b80a6195c2d484970056021c1bc402b96fa0b5449c8ac7036a1b9c015442d89a615d203cc62100f1109e39b8735159204ac5b886c0881b2ddc02982af06d1101e46a868887fb05b456843e78f7e15d40d88b0c878f223461f888e82930c141bc4071829201c21d5c62113910e965be8c49130204ac24285c08733187c24d43938cd618ec69243898c4e304a1c3cb77070e19ba007c621001d0e1e04b80b707090dde5bb812f17c10dc604b80b706f50dbe0b68541122d0db6426876d0ba50dae57486a886d32ddc24e8cca86c306b416a435989221182079cde71be203cc5bc43578d0a315434143558d663084344434d9c360db2194c3231ac1064e0c982da856b1e94554425f884a283212ec8b7155100de01b85b116fd09665ba8d1718d907362458bb88323006c00c801d124d062e5da860b16f105fe5bc86d70c162ed207cc65f12fe2e0a055cb670d29017e532869480b7281432c4051865a336201bc05f006e20cc5bc403782fe016c4ba86210b662dfc2d1805f0f9601445bc84b511be) (ReplayFast.packedGroup 6 0x1b54635839301e62de465a8c8a85e70b5c179440191b20d0a1f3cb7911920f9a1eac5490a8e152c3a643a7903e32c2164c60b17690b1e2cb853b0e590b064ce848514190aee25382da851f168c26385c684e3237c425425b8c4210ea07dc83916fa24e45be8a1b163625fc5be8b7507aa0b2448a8787148e29bc3f980ab08ee09c4147825b05ba1c0407d428f922a2c6c3c38a4714de25fc16383e916ea0b041d3828f0576183415b43a78ae60e9a160cb1b0b0a24543c38a4714de09c44bf82c70e020b7454682c1171e2c6c5238787122a29bc138856b05b90b265238b0f059210021eacd0d01b22dec46487bf11810b1e16089b310ee0b1c15d83d48a331af428c47838f0633f2397ca550e5d120e49c848280fb01f463b45c391922c1c02c44838f7e14a21ccc6550731046649f894119b5045e08c81170c1e0e621fec79711be1b4430b43d396f6068c5d3408b948e022a19cc975056d0cde15688df04f909a611986a081172c6c387404b9702012c2bf826909661cc439b897f02562ddc5ba8b8305ca120c11a83d316fd012e19c8269019e170c19b873116ea0ff45bb8483054e12cc2d289490f7618841198235094e0ec45be811b00960adc022808b060222a4212874a87fb2e0c5bc82690afe2dd43988b7709061cdc39a84b306222db4119823507a62dfa19bc731067209a43dd8337019e2dd45bb8493054e12cc2d289490b022de462b84a707fa0ec43c2c0450235170e2bf826916f22d7c259873116ea2ddc2418233046a0f4c5bf426996ea1cc45bb8269067212cc2d280cf1292170c5c080f90cbe0ce425984a70c6205245bc45c3876230145bf442d8fae2bd436c4337866e2e0a1e9c6450b850ce62bf83d30cbe06943988b7716ea120c119823516fe16a4295864508590cde263865f066e0ce42cf847e897f0b5425f86a087a72de439a8b830e6e0f4c1448b808f031a641f28c9c8edb2dfc24e830317a11abe5be8a1b015503f635783e901f91da631184b515ed1a2e5bd8aef0b55113e59f844f187a1a2a3b0c83b05161d823b2c2ad054e19a23b0c0cf116a0fb23afc303093a10723a4c79f02ee222a377c3110ddd1d1e3178c608413033c684416382c608240f0433d86061be20a1c14306790f0e18183c28ac7060c0c089a70ac62dda3a2c2d90d9a1f021a7c34f1b7e0c7418f8d9b17a637021a3cb75007a0d1a34ac695170107d60fa8b8089a7238426945838b062de2312c1530c4907460e88b80820304045bd408594da0212367ca6d0d9d0e261c48b82871f0e3c5bc40e797fa039a2b4c9750ad11cf64c5898e8d7f1afc5bb41ad8b6206b21d2c33107491cee4108b8088ff11fc5c1422184422dea31ecae50c791b7e36f8b7a8e5f25dc54b471f92f232fa387cb830d1e313434146698cd22dea049c0c70125185e30b889286db0ab41b640d78666035a1aac35516f514ae19a8990837f13340df44a192f61c3a22ec1550e3d0e4e1c9852a889f2dbc5c1401f8046007c4fa43c38c5e104a13bcf7d04ed0dce01e80fc845f195c02b422b9a76074e0e98b8080272f745bd400d801a0cc45bf400d96fa116c22e800d00262dec5bf832d0666239c46e8a3d16e905d6196833311ba0cb44738aef184d024656387b7155901be52386e88027003422d84550122004c5c186270be608bc4738b7e802702443e5800d089e115422e8c8d0c5e2dfc1968af70606239c03782e502ea16cc1b9891700f618dc26e8ac714ba2b240b0822b11c6004c3888b8080271d2c009884116f108ae5bb8345055a0a8c3348b7880df239c19887cb16fa0ccc3d38c8d0df1004e4628659052a2bbc52c400d96fe08ac22a862f0146113c22e8303001a1044397400d88aa005422d800d00de113c22e87cb01223234181862f0146250c009873114a22e545c0401396ee028c31a862f1286004c2d984a115520ab41518a5d14be2b243348b7880272bdc00a80130a2614b4034806b078608fc526422b84560c0c5bf422b802a0034227845b08aa01bc5bd822b07d2028c317841113162dfc48e8b811236290a048c44f08b611543d2809116fe0ccc3d384b50c5e0c0c03780a30822262c5c08b6d16f11cbe397871117011cbe3548b7480630e0c018837889b31364289438196fe0e045d583828e5b14dc5e485328d632dec33186b08e5712f43f647258de21b02292cb770d9a1cb4292414386622dfa0a0c1431a6e0504282471582e60b52043c4b30cc60cc4043471192ea2872334c66918761962294c52915591b963d28a530dc91c265c183b91ab10cf65bf849106791c1e17c83e28ddf1efc46743e787ce2de2008c01700220ea431384108dd32afc2a746e79a4a18ec29546e597ce14b2246c62315a9049e5bb8135091a049a284c3b10a921422289c51305b51b3e0428ce487fb0b6c28283fc8d833ccc58b46bf855e0dda025cb7715d20b54025811a872b10d41ca4093812621f2359c57f18591a7e47d8b768d372ddc0978a0e8d2f01dc161422791ae23942e74225844e089234ac5cf18e118963cc8624891f123c5c1468d8c4e26ba33dc3f10a53314c55543198a52259418c466f96e2319a256cb7b051612b2333c835196119366f88e0b120518fe5bd828b0e8918d6317841c8bf70d044a941e389ba2b1c0f145f5892216f61818064810b31ac3828db51a4a))))) (q (q (q (ReplayFast.packedGroup 6 0x18d448e864180d22de432386451a262df432b81d2836f06dc32088a316e919065bd862f0606168c259833d013a2e040db8b77093a0f0c0358641170601a44d78b090ed62dec3e580cf11be1be23b5c103143e2de442582888df319a45bc40c996ee1274026812501922dd2320cb77127e013409280c916e906de31783030966254c2d1833d036e2e044bf8bdf16f906de5c1854b036e197c11686e30db60cd427084028a972dec3e588e30e6219a45bc4533970606dc201440b8e621daa201c65f097a15d21e3cb83098e197c37c86e2835f20ec11683df16f104b64bf8b0904b5039644887fd078d00565bf8017002a239c2a5403b96ee04c43c2402d80762e041dc8b83077a03945bc8b1d025a05b4016412d90ce2ec2072c0e507720ef4318867716f1039601d85b107722e0c3d28a53129200b45d8805300762dec153849d01ca102c09687a507722e0c52985b112920c0c299853f07622dd2016c5b106060eec029849d02e600b44738384807700ec5c083b9077a06bc1dc8b8317020ef43d28a53062e18c40a48b78835f2db45bc403b8776014c19d402d82e60d041db864111ce2dec0d7802d054e0b841dc8b83077a16c41818053093a00ec5c083b917062c745bc403b94d21e941888a5d14a62144201851312de026c209803b025919ae3358d25128e2f142c8496196f61f2c2f140718ee601c416d495d96f2182c621495b925634924acca2b143228524aac92b12d9254e2d1872c917f2b3c45f495196fe19143b6494d9bce062a4a5c0531011146628c8b7c9283188418189d48977250c30384bb161225d43108a4e8a1f0c0c24e850e927f0ea4622450f96fe191428782d4926f007c0b549318cba03aa352c91514361a92491c8df111511962d28464923f38141a6491b92fe0ada481c7cb0cb10c4e1898d25128e2f1423948fd91aa36d44a3881f1b3611ca47cc77f19f618ec6cd48cf8f021ec438b87a311f10df61be8b768ca319445bd41a791aa069a45cceeb129921f6775895086173bac185472394c61c8a43dca631da920ae4158722869f0d3c6fa483f869e37da005c34f00150c7618e8df48f630c746fb4781863a002a336cb210cd91b5659086d48eff2c846f9466b98d619aa382cc6b0e090c4e189866a8e8b210c3c043a797ae0e9a2e1c8330b850cee5e38b7f067605cc47346258efe2e0a08bcaef10f9044e089811687fb20f41fe45838e521d12042c0850b0505e60bc862487cb1ec41f247ef92fe26b2397c7ef16ed15b6491856c837306e45bd44c594a62a82134cb2715990656262826882b706540ad468791722dea33bc6871705047e15680a7023e19da373c9370e5d18160be883e8b33166414b431b9c4e31ac382831d16ee34a430289a70dce21ec18d88331a56233c5908a891b3523ee5208d5c90430a2c41048f99a560c6a472c7b7158e236649c8aaa91ab0c4c38248cf9bee37cc63e48c182ee2ec23d1cdfd0c161e8a43dc00b1bee1c5a302cb771a52269c0d343a786220e9a1aac29505160d520adc17302b5062e302818a84ef3df43a089f110f609da45cc8c9123d22be2bf81a90ae915ee5bb80530af516262c48b7c915713740b147c594a62d045c08b5516f11a660b183b08ca31f1434c88590d110df65bf849d05aa1914026869b06fa04a225fc1a9097d0bde17b80b908250eb64bf83ac8c5718ac32848a396ee032c151837682332a9408c489396ee032c354451d8c4214722cbcca71705109e41988c70b2d0b4e21382d290372e0c18883de8efb2df4631881a8ddb2e0c1dc865d0db100960198024874f0b643be83a687cf29245bc851b18ba0f9a1adc35b1d8e1bb2252c4a50b5a19421f1c5b1067509c617f83e282b305640a8815716f61f2c5648270911b09bc1ac48878f3e1e741d5c4c7075521fe5c1828918aa32020b7c16f0a8214c243ec8dd184e0b52264c4c9139121de2d98055067521ae067826f0cb1214e56c8ab91569212e52f8a5d154a2ef21f2c79707c920fe0c288a2906b3cac4f38f2c905f2e0c4bc814890531c8c758882a8447088c215433b96fe124419d410d87a604322a5cb7f092e152a411c0b900ae2e02410c1a508d51f6e3ed8b7a903f36b431d847481072ddc29f85410762124c08d89f701051dfe3bf83d09017285c36a4805985e0e123fdc0110efd1fe63e58bba8fe70be429f872c8e471c8c7638ed28fe30b541d48ce08023127405282fd0021164663585908fdf014c24b8cb68fd3138c27681e08fbf04bc04d812c8fb71f2c340456d860a27545bf4097812e02e420d44759b6a349207ecb8108ea287c07e445193060ee436e41b9845a11420dbcb830cbe08b40db81b90ada1b8a3ecc4b512b11f0652987ac852f0a5c1528b8c821f11b4087442f885e18d23dacb770926303a3d5cb8112ea11d2007c5b1001d1e8e7048e1e8f1724e437447898f222f521bfcb7711d60dfa306cdbf1b8220a44178b8e8b2f2354462457392861db21bcc05512860c0c24885b106f115ae49c8cd684b7096c5c14401918e10022aec6310f3e093c498420d87720ef45cb8b80840f01241068206889f113c5c1454b96fe0bfc5e845498f4a15746434547941a312c505408b81162e0a241cb1516621a1223bc7cb15be2aa221dcac7090509be1378b7485e30b5c17843938fa619ba079cb211bce) (q (ReplayFast.packedGroup 6 0x23843c78777050e06441dc8b7f0bea16c428285c6857b2104200422183fa2e043988bcd16f907f65bb81fd093a2dfa0fecb7516ee07f406580cf0dbd07f602a8b75157a07f45bb8993132a0c8c2b98841100e237c3ff8aa915f20c4449188b30eb507f60fe89ad170107f60fe8b770ae62df4403886683fb2e045ba81fd00aa037c4208b1d120a07dc25387f707f107f60fe8425056e2df20fec05503fa065c09080cf0f9907f65ba8841163a24140fb84a70f960fe2090cb7510822c7448281f716ee1a6c0fe82ad0076048428280a10f0907f60ce81970ae6210458e890503ee129c5ba888d0d12088439b8735052a231c1888aa3191e2aac5548b33167a252415e83cd05b62e3c50980350e7209cc1d98ba48047384c3028e108043008c010810882f705ec0be84588307060c0c2845883f3006400d810881ef0ab41b040df96ee03344208b1d03ee241425380df033222a404181fd03f223ca06fcb770926033405080df01ee07f44a4441786de2dfa1fcc84107f22df2115c841163a24140fb87351796206c27a890b02e20ee41828417094614ec115411b896a191c08d43f996ee0154401880700f618dc26e8a5f14ba1a6456488b90cb10f9e34284b30c6214d2037c06f166a2e02045cb831082022a1b0c2a707f10d263528b7c837706ec351411b96ee1efc3af8949076222e408d82ad0d1109a6510826880df2df43fc806e83af2b5c36a400f96fe18841dc83e30922003c18181d711cd0d1e5bf89410ff90ae631884a2838722740e141ed96fe2504007895080df2e04037883b16fa2afc49c86af057218843988187157e2dd448a89391436279447084cb0f1e134c3bb851b029e2dfc18181ed09ca1ba215ccb7d12722afc357818714360d845bf83490da616dc1a387bf00560f9c2e9418f80ba1c52037c06f16f904e63bf8a891b3502ae137877080df01bc2858939100e04e2037cb81157e01bc5928a1b122a2dfc015818f0156061c1a386c505720d24398812d1a8523065648b94831f06ec0c741438dfa25ec521406f91820de403780550285230655f847f0f4a0de41dc825b100e2aca1f1c3e316fd0de61bc8b7e91732ddc153826f0235057e095815e86bb0d744ae41e383c62792243c48706910d6e1ad8f0c916b36d44ad48919106185a446c197033a19a243fc22d04de1dc2395c3310cba1caa1c3cb8112f20e1a433c7bf158e2ab2428cabf0a362aaa39ec36f0a2518766f3864c89632c6c39e44998c3a1264258436d86da2bf237cc6790df10dae75d836a906f33ec1ae413d8c5e2302044cb770a0a04f404447fd8ffa2dfa40fc97f1359201631084b50db11ff63b6800f11cd1e16454819886d721ec1b542c792da0b1a3b5c235046619123afc26f019e32b2320c5b30b461902384c97f161d1be651188b88db71d5c5bc46b192ea0f22348c61d0c222e32340c6091e323c7a2f1cb7b0e62178a1c3c3871701192e2bf81628c8f12d425342239b7e3704101822313e9143e5bf85a30a1d19063e58aa88c6b1e8c6f4864c887b09bc21e45bd80aa252a2d0c2d906462f3a2cccb77054e30122c7c4d705b503de5bb849301ed152e75e858e831f063c3484533930625fc2f9450196f6032c47b44498daa25b458981ce842f085c22444698c4216f222cc50116f904260848b7e88572dfc198876c86170d14185440b8cd6207c6cd43c7814a1d7a1becdad11f90dae45c83459d8e3b3a192c32517e20dea0dbcb77092e1aa2063cb77013e014c1d880c708d103e603581b70cbe2e0407c825716f106de0358b79036e20ec116887f17010c565bb804d068906de5bc806b170206dc45a831510fd06de5c081b70f4a0eb4303857f13ad06de5bc81b717020a2418a84bd075a350c5be43158e622ddc41b8b74858f18cc49741b781ba06dc5c0897f00d6294c5bc82c7045a2db2163c06b036e2e0406e897f16f2294c16383b916d90b1e5ba828b034a198c0db826f050a03741988b8112fe01ac446825708c611b425e86150b3106de3588b7482bf121448482d881c70cc42d4815e81bb2e0c313870880d70c0c2d180dd0966254c035850501c60b1c18a81b7092200c218ac0dd01c60c0c25989530b4618bc5c1865f045a1b6c2708532858f2ddc24e8047014a20120dbcb7d170225fc5ef40dd8606168c259833d12a601ac28280e3065e0cc45be864501460cd446e83c701ba0c545ef8b80823334ac63240dd96ee127415180dd004d038e18184b312a601ac28285a3067a038c5bb849d00622ddc197836b16e9038e5bd87310f96178c5bc40c996ee038c5ad406b8232152c0648b7700d603345ba406b81922ddc2d081b700d61244006809d0966168c18183d7067a0b1c078812908560134325834117822dd20dbc0c9013a1244181862f083a0edc25985a30776116419e83c302322dec5c0816f16fa2dd4388837c8233021c064cb81036e25d45ba80c911462f7c5be40c98c8e2e040db897516f6102c0648119139e05245bc4119836e2e044ba864708162dec06481190e6a1cdc1438b78823325d4504811916f1102e5bd87cb145e102c34040c996ea2e040db8975013a168c259833d06062ddc24e812f01920ea431a891d0c81191e5ba8b81036e25d404e85a309660cf41818b830c8e25d44518a2f056e2df2323c54b16ee127409780c90752) (ReplayFast.packedGroup 6 0xf14632809b1bce37c20a9c5b10e79028668b80a081cb069c692408b87aa16c4284816d122d01be226874080cf20cc0a98731004a28bc0728b7f01ae022c470806709a61f2c3ed89fd00de0dfc00a848082a703945bf80d7004a022c5bb883302a629245258ac9002a1f2c46f86df13fa27820a9c15316fa24e437441eb899a09c20efcd9b0cd5054e072815316fd075e5c18b43105d03960128b7d01ca1e2c49c8a4914962b242a38a1b17010756419889081cb2df43fc8b7d004a03940eb87310c3611e45c18989131a075410e41d796fe03940bb8b7700a60abc0eb84c703aa1c1c23281ad0dbd075e0728b77055e2dfc02981770b4a00945c188411636262c1f384650132127465b40e596fa03920eac65f10fd02be2d485471426033c212857b0c8a02ba0d6c731019e0dda072c939157e20cc13480251702142c595891512ea0ce43d0893b1a8628a451689b5136e26e439b86f501ca146c191858d11062ad415f8a6e815f1094057419d899e09c416a4167945e1cc42508b711261056e3988a2f0fa62a9c3ea89571411054e012872b0115046e119815a813737f4305891e805b161c27e4025804a12cc5c0802d004a012c04d811b12fe2dfc303876d05222dda08dc025005a021c5bf409b970200b4012804b1706197c5bf87ed065e0cd4303859f1612096a016c02d02362e04012815316ee2df404d802d108225fc50d884b03da0f7a0a9c02d02362ddc21580248237210447087cb0a89026e5c0881f005b1d5c5bf8b75023600945c1830316fa131c31085a5033615fc3dd872b1702286c0168b77093a154c0b981610a72078429f87730b02026c06784ba823704ec5bb80250ade1db2033c83311c21dda016c78f106617840338392804b00b45bf802516ea2e0c0a986210b62232441984cb16ee014c08d415388762df2012c025170104ee3e585e2824328ac50c8a0c81773c6405d40f589ee136c36c40df8a0a06b2038c39700e100960128b7f027a03d40908b750f1e2df449c80de824303d4398896081ef109424880ea81eb2dfc012840d16e901f652484de804b2df45c08939004a238441987310ef22dfc0168b8300fa188425a836f0c8e16c41498303143611445ba87770322249c3a585f504bd003e027800e80fb2e045be802516ea01f43c7893901bf065c47087cb15be1e743d68529160a295423d84dd11fe1b3401e88150422077a05dc76301123c8a055cf190e863c8c781836a81430d944aa4089868a21f203ec02510661f6a033c15302aa1f5407a402596fe00b45c18b77093a019c137843d01422ddc15385b10732188424e8053150e065c14986470112141403e828d004a053a044c5b116ee1274044829281432e045be8b7f16ee019c24e843d00a609bc44280a716ea0cac0cb883312721f2c3d688df0cf62c1c23d84c109ba28440ea8698808b155c41a8044810722ec2d3406796fa019c49c8477160e1b7a033cb7f005a2e0c3108bb103f62dfc0168b830c422ec40b6864716ee12745ba88330f96040410486de80bb060c01081d6808b149c413403b919205f40c28166805b00b440f8b80805b2e045ba802d16fe00ec32187a510820a242f485ef01561f6a01dc40d16e900b6016881f170100b60168b7f09962dd45c08b1d060616c4464884116ee014c24e80f7196e026c022826f00761414149805c808b2dd45bb8053119203dc24e8cb70136029c5c085b10d0e033c01d85050526011202ec5db19021e9415c4045963a210455785db06560c42016c02d103e2e02016cb7f16ea0484022826f005a07f45c08b750516065c13780d7060616c44208b1d033a07fc02e87a514be29744b8831107ae25245be8323127a0c3c1aa822b007a18a40a780a100cd017642080d7163a07fc0ce828b032e06441378491060616c4384886912d617d42088bb10a0a1e7c0b68293094604ec496868300ba02ec4c2838306f60c8c4a181eb040215240a782850e8a00f404188fa8143083c1058bbe81071ca4187402d89222ddc2e08581054e00b40508082808b2e0409080df02422dd45bf8b7700a61244066869b16fa0d1c022412182422ddc1488b808457252414581970322238428280ad07ee18c42ae822b0d8e0b62148c731179a2df2090cb7516fe014c090826f093a0a9c3ef8b7d0ae6065c1488b80852712d42e3412190820a5442087db16fe0c0c02985b1093a0dec5be8b81093a014c18185b116ea210458e897f1a1a07dc48281210d360f5c4a48537094e0aec29d8d0900760e5c1498356852b1f6c5bb422b92920a2c0cb81910a0a24b41fb80050f3e2ac20ffc3bd068224140b98bb08107035c14585b101061e9c1fb894902e624b447382f305a9011658e83030b6221044bf83df03ee241402286e50456144a0cec9871acd037e420819d0bc101165bb80cd0926160458e8841120a07dc06f84a7008a07fa148c28b163a210450d897f120a07dc25380ad0ee6058c4a4814f09ba00dc32b89e4845725fc5bb80cd1082064401d829505220ab415986b50d121cdc11541ff83fe252416d4221918e101a0fec1fd103e2e020fec22103fa2df41bc880710cd07f60fe8b8086ab17d405641fd908207f45ba805504421f2c1aa8b1d12fe24140fb84a70bc2105c4968b7f07c611542fa419d8faa06744208b1d12fe24140fb873116ea))) (q (q (ReplayFast.packedGroup 6 0x545bf802b096a0c0c2d883d7052614ec029813916f62f6c5be89391702031407d8f3d1e06286c11685430c42191c03c8145001e08d411986d909ce138436e89751e32026c486857881373ea414585011a4e1e247588b7d02d6268404d8d1701c9056e4ba859281f72dec11a823317b6188406c83b90922239c3f285af1781031625a862103f60c5a061c5770bda12245e0400f802a2dec0298b810f1e12d4119883b0c422dfc2d88303062e01e4149879f07b62dc45be8a1b018625fc58e8b53001e1b72061c053170200545bd878f16fe20ec25a8621062e1e7c1ed8b7d046607ec06285d90516030c26a80010f520b62062c01516f62f6c0298b81045a1e3c5bf883b096a188418b879f07b62dc45be8ac7143616c41498543046605e428f83a905c20b6448581d311d61e240e1826a8187180c2d882930a7612d418183d70c420c5c5bd87e507b20aa4100829909160dec1cb80c3018a054c4f1841c805712d40158b7f0b62150c2e3402b970203ec5c08b2b002a2dec029878f0f0e08cc5ed862102b61e9428d82e10752165c180802a82b722fc5be413991aa031e2578d26816b3ea42c540af8cc228bc19c40a19f421652045cb7b0cc2353a044c85f10ea06ec0de867c80cf19143f6405d99de344402e8bb480a700542578b7680972dec0d5823304f100965b28024805717f427584a2804b33a401540199efa0d1a00ac0251702075c00a8b8116fe15fc0128019145e25d41d285a9033612f4201872b0fda059c0ad883d0bc100ae7be82ba803300545c0802500320a04025806716fe066c015864b0ede2df45bb8053055e25d450d8939015d019e00a802500320a043958b7e80970054033802500320a0425e8b77170225d4419804b0112066c2bf816316fe16a40298b7d12721b9c19c8d4315922f2c2128a29145a033c583879b179e214c0b2808b07620a0c46588a703a9022e1b880bd016a141a044c02b16fd012e00c8025050200543958b7e8033012c00a80190afe066c0b185a5170200944ba81f716ee2d7c2eb876f0a7e2dfc29580c70339012e69488d50032366c18987b1051a019c00a857f0336058c5c0802512ea07dc2108f8d16ee269c3048f7d0f4620cc24d808b1e7a2dfc7638b7d1d62350c39087370096345c12c8b571c4e04e41b18d2b0cf23aec415830b1d9e0dfc044874113e21d440c78de71c4e182c6fe802501422ed40bb418f80ce10847c68025170218247be8f0f01a62d946398fa104b603a41158595076a3e0458f86f31e0505de65d89a502d5022e5c0802516be00543958b7e803300545c0802b16fd00565c08025002a1c445be4015804a2e044ba801516fe05dc00c86bf019e350c5be401982ee2ddc5bf8053004a2e0400c808b16f900660bb8025170225d400c80cf1a862df200ccb81004a2d7c5bf801500320d120bbcb77002a2dfc06684970b0104de7be8f8d08420d5a00ac02517022d7c00a840d16fd01c676e817b128a074200ac025170200545bb8b7f00a601c45be808b9696126c419897512721b9c19c8d43064610945148a2d019e2c1c564852910a61e6c561888306da0752038c01516fe2df40128b4b1702126c4198b7712721b9c191852915862ae40388a29145a27fc4418765084e1cbc59485cf171e029c35c889f14e229d4554407192722e04012849b0dce0c8c2948ab915862d2c4198b7712ea331c39b8ac9065208843cd8add01160ab403882a681172e0450d8b77092e03340298833004a1cbc19380a7026e2bf444c831917ca220a038c8590c2d00565bb8025170225d40fb8015055e05dc3118b7f0b6207ac3b487070a26031c0cc8206802b2e04012897503ee2ddc4198b7d16fe014c2d880150672350c21280cf00e204c41938b2f055a029c4e787490a3901c65be8025002a2e044ba8d43019e0d145bf401596fe16c45c08025093620cc4ba81f716ee05c4066801501ae125c108808b053e0e0c5ab81930036007401a86eb02620e6c0388b2f18d2218434885f7031e245a0c9cb7716fe03341a2408b96ee16c4108849700a605c43978327014e04c40998135011618c4308869115fa2ee42c388a105ea064a1c1c7370faa1d92153c2ad054e1a220dbcb77019a06da038c2db009201c2140cb8310820a021bfcd1102f6060c36889a511be11640b583798c2e20042a08a82868b16c45bb8293093a160428242bb8576253c2c5822b068a03a21b7c92b08e90d9611580e886c737f4702860b0c66379c4aa43619e3e05ec67840e5925603921a3cf81068d0c6e3aa831a86af0afc50343559f4203a42c5822a868f3df415d894f0b1608ac1b1834588e20cbe21082be86573e0415d431b84ee3e841b1858b04d10c3e79883a085e7110c7ca42bf95ce1d4a15dcae71f290ae67928f3685673c8c3a142959e463cda148c7810e31002e0058718851b1e0438b428580161c5a13bcfd30eb109c67e9870284d33f4c37f425f9faa1d6212dcfd50e0508ae7ea86fe844311ec2d0421d906608820a1c1431701085e41c84b08423194c24c4179900a2e0a08ac31b16f5044e08a811281f72b0407d415782ae05e201dc03b16f104ee09d8b7a8417161c10b420983fe19b20cac19f032907fe335877e83fb216c42e856083db232c0d3cac30d25026e7ea860b1bfa1e0438c87b10f461c84393844d04ee) (ReplayFast.packedGroup 6 0x80c2af416389062e0a027cb83163a20e4027415b930e343a072c0e500b9055618184910e8d031e0638b7682a7191409e403995de010a019c039006504f62bf84b313ad04e619a864500da132209bca470f15046e4e88afc81571c1433587b103fe31f4695836b078a02ac36740fb83fe3812024c3e50091014e7c684210ea2014a07ac7c707fd037e5c085cf01bd00ae1ae863b196a366c01540ed9082237c3ca40e78f2e2d62071c0f919190386373830d0185037e59486aa81af067c07340338066053a06ac2d910921e5c30b40d19e3e07e467840c781c20c52062c5b30a5e2e2a061c47b0c7102ee15685bc81670c345cd40af89ba320a022c1e7008a0cfa056c7cb15722b6c03d408b9252022a055c021030633b204ec9f50ab5026e1a0841081172a7c4fa40539efa1084029405f94ce017a02ec7050815013e5c18b4312f21a12003c0071706013c529808b1701013e5bf800717022d7c5c18839002a2dec04d8bb102da0f7c3d28a5d14be129c02e878f133a206c5b880f7013a0b8400a8b7b176205b43d283030946001c5c18a5f02e616c41a0804f00ca02b45be86bd14360c941cf877c813b2f345be409b800e2e045c188390c623202045cb1d10722d043844067892a196c315405d96ee032c1d8859880a73e047d083b504e2165413480e880973ea418d4025804a2e0a024cac718c6153a012c98b0ced00665c1898b14a6113a007c99d0ad1002613480e8800f12d4003893916f9001e00a8b7b00121984324865517b62e04003828b032e014c0c88b7f16fa3ac40578a1b1e32114436e897f001e035406880cf01ee18842fe8f030092379c00c802501da1fc404e80de804b00545bd86611e7a3df409c80071b3612bc69383130f620a34714841f0c9a34ac415844d0e7e27c46f88ec70cbe3ea40298dfd0ace182c75d836b1d9e220402e802480333cac796892513de2664174816309ba09aa007cb8100a600545bd80090cc22df450d86dd12fe114432f80af0272001c6cd84af1a4e0c4c3d8828d1c523ac420f800f1e7a3ea432486550516065c3f284ad05421e8c695882b0c4217f478180490c0211346f38f7d121e37c42b380ab06d627c40f984291f363b1c04d80191156249200cc98112fa0c3433d400f802a2dec00486611702014c007897f17be2df2007c01516f600245c0800700a62dfc18185b100f2171c31086490caa0a2c0cb81910a7a2df40578a1b08a217f43a581cd08510026004893916f900265be8b81001200540038b7b051606e4029819712fe2f7c06c8b8710720ee43f7808b0bce06445bf8bb10922054c3cf85c508d1002600a8b7b00120efc007811b09a9003e00a800716f60a2c0048197077e333413d802f03e6053a004cb7f002a38a409c80071b3612bc693831316f60a2c0dc88cf0f621e8c6958eb11056182c6fe8b81032e014c0c88de71be2159c75d887b0616003c06c80d501a23cf450d80cf02b63c6405581791e06012c7d48ec71d9e01247be862113e2165c17e805d01763c345b28f1f00322c7c651816309e600dc004405d9b36345c02e4049922a2afc28184f70091012e5bd81970afe019c025819502c207a40f0400f802a001c5bf861317022dec0cb85ab1436035c79e8e29051606e46cd84af1a4e0c4c6f38df10ace04e43d887a31a563ac475d887b095a0aa43f281790c06243c78183c51d8e3b3c6888f0d00a6031c00782b916ca172c0598f7d018608cc11a80671f52233c415830b03220c0c0048ca30e822c7c4f880c481af2dec25682a9032e16ac3f2828b109e035c2488bc104f6083c02882fd029e195c1c0839d18a1031e310830302f20c5c25181e90851031600a800716f60a2c5c080190c4202ca061c28b032e00dc12a81f10cae13fc0f140b3922a03d455f85030091026e1898df10ace3aec7678d111e1a034c0078b65163e0afc7c0825f05e60d52024c9e50ee9003e78f80b31e3100260b685410a71001e5c080070fde005400389971702014c5bf800f0f1e2df450d800900920554337404980a6001c5c08b7d0f1e1ea45a84009897a2dec32f81b101b20ee419880e30fca184c061861f05520022007c0071702014c3c7899716e2003c52a8adf1765003e0038b8100a61e3c4cb8b710b7e2d4429488eb0f3a2b7c4d486cd0fc62052003cb8100a6001c4bf801516f6003c3308bdf16f9003e5c08007001e00545bd804901b234345be4049802a2dec145827e805708246214007800e04f45bf40079702014c0038b7d1272286c2284007802a04e46fe860b05222e04029878f1e06003c3108e2916f600ac3d285f307d6197c33086550c921f5c7d48f3d00923df43238de7063a1e8c695838d16fe16c426880790b8e1e7c0a285430a762df45638939015e286c78c86dd12fa16fc5568ec71052113404d85851e5a05a46a0899b0f06001c36188310bca0b34160409b8e7e27c409b8b6511021be42b38df11a2e031c07240498f4a18845608a4b14922dc42df899d0b6a03ac5bf8425145e0c0c03c85c700ca1d2c024837b073e0d22015cb8100a61e3c0078621002a2dec2a6865f0cc22df449c8a1b10e625f436e400f802a2dec11a82330c42014c25a800f16fe16c4181831700f20a4c5be802b15fe297452f899d17022f7c2b4804f067500ae5be893900a62e0450d84511d8e)) (q (ReplayFast.packedGroup 6 0x1c6d6833f063624e419c8f7d108a017406d86dd145228b46cd883f05022ddc694828b083e269c04088a305460f643e88c8d0a52345c0ca8d2b18ca20ac055806f13e201c40c088d10cca0622038cac3170218247818dad00e202d40c4408196fa2e0450d8975067e24e436e8b77134e3ac471480071b5a0174140841f004e21141458d29107e366c19c8a2d1452036c18d8f7d0dce3b1c3048f031e7a37f431a860b0f3a2d2c4d68d2b0592319441585291586345c055831300de310c4f8829f11a2020214fc60b1702286c4ba89390dba34a43048f031e7a05fc11480d316ca066c58f86f31bce0c820c4c6cf125e33c40698b6503362c7c379894d197502d65c08081920e183459183c8804f2e040278b7d17022dfc4ba8e291436001c0c4829f1272343448d8bdf084a2ddc25a80270c46228c3b488930546144c16d85b301220d4c2f580410cae0b5c61180810c7d009e7588dad16fa2e044ba805d0502107c5ef8b77134e20fc21084b51a52246c21281371efa343458e873b1f1a3b1c5bf860914363c0c79e8dfd0c6a182c41c8b431a2e34ac189882b18860dac03789f1004e2e045a18839123628b451489390612024456d888313a22bf2013cd9b016a0ba444d85c915fa0ab405389b908ce009c0e9812f0762195c28282f9006e0d1c28840b59d6224bc6fe8b810c123c0c5be8dad08b20b1c191817f01a632ec05a43478b9a14da05acb650de602d214fcb8116fa2dfc4ba8a1b053d06265be8b8116fe25d47148a1b000e0a2c19f89390672036c36e8425145a12d45bb81890c46228c44982a3105a1da4194850505b60f642d98beb0a621f443cf8aad158e2ae456180410cae0b5c0e9863f0b9e028c65b80550b7a09844074189800e2df45c089751a86017c7be8eb11b5a24e402e8281083e286c36e8b77107e108425a8339084a036c7c68ec716fe18247818f3d1bfa18d43058d2b105606247588dad16fa2e044ba893900ba0a0420f883f0c6a34ac4158ec70c1637f450d86dd16ee269c21084b516fe18247818f3d0f6e2b1c19e8aad1efa16cc68b831318860d143c485430b8d06266cd859103120604468879119c6310c1b5892f00de27c43a8819d01d208ac0dc8c7316ca034c4e78cf113a219945b989f6831336b45c0897512720174140841f107e18d4695882b0c1637f450d86dd16ee269c69483391d8e2dfc3048f031e7a062468b83248313310c1a280370cae26ec0e9405f96fa24e45c08a1b0a161e2c55f805f03122cb21a2cf8d06d624bc03789f10ea20674074822b037231cc5b280d319e201e40b5411b939e046a19fcb7d17022dfc4ba8a1b053f0c7449c829e8677228c19d433d8f6e2df449c8b811436142c28c807d16c50cee4498328866b16cc194caf70a25060e2e1888882f72dfc0bd818302d611643688378864b01746d68a7701f50c8e6fe8eb116fa08a4678893702fd0c7632f813d0ed61b8218dcadf0ad5093e127824d08290c5e68b8312862b079447287350e6e0c42189cd2906fa36b42aa80fb81f6272c671430b9b5a11cc4058563089109ae5be8b81122a286c2998abf04d5082e105874c860306140c0817d11d607e217ec5a30bbd0bd650d86b085e7011c22f414d828a05342cd87f2859b2df450d893512161faa0e7c99f039e244468e80651612074a05dc69b017627da164c7d10a2d0b1e483850d133d0afe7148c431bce207215dcdad0b210ace3c78b9b08f509ae5be826b03a50abe2a1878913410aa63fa87890c62150c29b42a7859208a2150c0d30d020ae214fc0cb019e1d9c5bb42099a2e082214cc97f1a0d08865c181b5108e10e20dacb8312fe06d20e4c22b04420722146cdad1b360a32148c9f50641022e6f3808b16f10a3658f86c11e563cb449486f113de073c662421d82ba0b6a045cb1f01160872142c1d705090a0e1a78284850320fc14241d783ae20fa0eac1d5107d09fe41b895c84f7236c34a40d796f6035c61c40b395be02ca13bca2d0c7909c644082951e563cb44948f1f13de073c1638cf083d72d940f540c78546031a134c88104bf3c7c5b280b5963e02d212dc75116ca31cc0ce81b904b308ac074425594a6264c4ca8a0315d907ae2be8b1f03d5056e0ad8b828453152c1ad422188423e7a004cc73057e002210ecf190d821bc43058cc483c727c41e281e2840f3c7c5b28b1f03370cac197819d040e03a2004c19b03720022108c2370c421532107c77b0ccd081e11584210371080e501898115d9080625a83ae83ff16b4152839883f70cf41d440b598e6244c7cf8755016a06ac0cc80e883f31b4416e8791112d07ce7cf81c883e3379c32641e993e22d940f441eb9aae1d540ce80e9045610840dc41e38ea222040ce8b6503c603a20f4cc73057e06f40dc836483c731cc0dc822a818b2b7c06240678b5a0a9403341d78e0a0dbc02e41d586fa235445a41cd9f46096a05acfa3016907267d18594837b3e8412d41b99f4202d20d8cf810ded06ae7d48cf6833b3ea412f419b9f5209da0cccfa90df5065e22682b2832b07fc63e419399f631f2072c37316e900ae072802a82e719540b9413f91be04fa057c57f015d06464aa880a831f08a46914177843a2dea072c0e511f105ce155811282db2b840e44169898e2dfc4a080110b460cf428740b981720fba0b3cdbf1b82) (ReplayFast.packedGroup 6 0xff418c881880e32df40e081d080a7127c4858d1d03a5009e003800911be2df45c08a1b1426282c45b8b7f0f3a1b745bb8425170612f413788330cbe327c3fc8183160e21bc56f80af00aa0204408828b034a30543108941060614140a9852117c6058405e849e80132e040388b8312fe2c7402980271e3238a47818eb116fa3cf40038dad00122e040388b8312fe014c5be8a1b16fe01ac0da883b1086211c110848516ee036c1518a34801304dc6a182b71a1a2f7c7be842516ee34a460882a3014a0df40ea8131025e0a042ac841f16fe00245c18c8d036a1f443b040099f1a18bc28283c310da1c744cf86650156366c23981931a5620ac7638c65078a065c4f8800916ca22046518af70f4a29a2055c93911ca02443d284aa80e3014c0138b8116fa01c44bf8d0d17be2ddc1518b7f0022250431f4071800e36b4029802701762c245bf8b7d00e224e45c0897d130202cc6228d271d6238a41168de70506107c1a7837d0c9a34ac4158ec718ca032c6cd847316ee12d4247830308421da4313854d0c92195450d8f031e7a0a2c05585b3171612ac3f9879f048e093411e824f0a8613ac27484e10282088c2088a511efa098c13f848b05820d14430877b0302061444d8231058502ae14580071b5a014c01380bb16122dfc5be807112722e044be8981016631146938eb11c5208b46f38283083e0d3c1be864d1a5620ac7638c650196366c2398769096a189c2a686550c92123c300814d0fae2ddc2108f8d061a3c6450d8f031e7a06345568f7d09ba0464212848b0582345c0b3802b0156062c0f4819704521b0c78f899b05723cb40f541199b5a31146938d9b08e60a0c20f834f06fa1934695882b16ee23ac1818421096a3e343138f1908d2104412689170a7e141427489f5006a09fc0ed89c103d1042e62784eb0955032e5be89391e062e0479e833d1efa078a059c627045a15343248655061a2b7c06182b5016617f45bb860101960a8c052849d0d1a0da4233873306ce0dd410540bb96fa24e402980271702286c06d86dd16ee0a8c5bf8011128218fa045c7b7158e12d44228335155901c60298b8116fa197c0388d0d104101c625e822d0c4e197c2998a1b0a9a0efc1e088a504f20a8c5bb89390db9014e0138f191c523c0c5c08eb116fa3cf40038dad1bfa182c005841f00e22e0c58e897f107206d47c6842101162e040388b8312fe2e5c7be8f3d1e06009c78c8eb11c52001c6d6860b1bfa002c20f88391a2e075c02e86351a5620ac5be8bdf1a522dfc58e8a690f4a320431881b50606271c17e853f028a0c94621836b032e27c47c68de703120a9c78f82b916ca31cc0298b1f055e0a32045c13717be3df468b8b771a5201740eb8555134e18d407d8d2b188620ac5bf836b032e27c40048b6511020a5479589291e3e1c743328cf11d8e24ba040c0bb16ed01c6013800700e202047148b7d1d62022a040c07117020a444c0897d061a2c245bf8b7d127202047be831b0216313c2d9862106062bcc29b4081800e36b4714802700e22dfc1488b81130225f418681191b363ac43058dfd0016107c78c8f3d1bce0d3c3d18d2b1056083c7588e29000e36b43058dfd0016107c6f3834f0f4634ac415802700e22dfc1488b09170226044be830d0232366c18f8f1916fa3cf4468842108ea3b1c134860b1bfa36b418f88d108ea20746218f3d1e063c64005841f069e1e8c695882b06d6065c4f882e91702286c15d808112da2ddc5da82a7093a3c7c23482b902122d9465d8725033509a67c6859104e1083e76382691d6238a40038dad0c1637f4005841f069e1e8c695882b061a2df449c80271e323c0c5c08f3d15be2bb41598b771a52269c1be881d18860dac0cb89f11a2e083a134cf8d084207a4621805d1039022e6d6860b1bfa002c20f8b8112fe2f7c69481d506fa18d4695882b16ee269c4d684210c4212d47c681371efa24e478c8f031e7a379c40e8c4306d6065c4f8808b1b36024468b84ab10160abc153826881172e044bf89ad1f1a04dc7be8f3d1e063c646d6860b1bfa002c20f8bdf1a5207541be86351a5620ac6f3881d18860dac0cb89f10ea22ddc4d38189054e3c7c15c8b6518e606e40cc80e903563e7c4898d17011507a6781836b053e065c0f4411996fa24e4758860b1bfa002c20f8f0317023cf419e8845158e12d47638f7d155a18842d984ab00f2150c3c48de702d60d3c39387a30232078a14fcf0306d624bc14f42719e062e0440e8c4306d624bc0cb89f10ea20674074822b037231cc5b2888104e20a7c49481810cc90a7e7818b8111020a541b081e683c73c6442287b7158e12d47c68aad0c4210842d984ab00f2150c1578789098605ac0f14291800e01c45be8b811a86017c7be8f3d1e06009c78c8eb11c5236b43058dfd0016107c50d89390dba34a40ea837d0c6a34ac4158b7716fe3b1c14882bf06d6065c4f88d9b134e379c68b820e8523182c6fe88450f6e2b1c25a8aad0c4210842d984ab1bce150c157881d0f12310c1a2420f9b5a202c5da82291e3e0ae45b2819b163e1b044948a9f05221bc20c4cde71a2e202a040c30d15be02cc159820f0cdd01c632f8b8100e204b4119823502a62dfa038cb7d12722e0450d80db063a2dfa013c0270032009c5be8b811d8e2dfc4ba86091c52286c7818eb11e7a)))) (q (q (q (ReplayFast.packedGroup 6 0x2e0450d8b1d017a25ac43682dc81af166c29d83f681572d7c5c0401997062e044bf80db00322df45bf818f17062e045b68a5d0f4a095c03583e1029221043e58b1d001202b406b80ab15920b8415e8cc7148a256414382cb11961bf45c782c51485036e5c08b8312fe002400c8ba7033e0f4c3e880d910422e0c5be8b7f01af0d042488b81163a003464683030c5e0554032841b096e21b438e816f05e22a6200ccb8313162df45c08b1d00f20f84012801915921f2c0a48cc7049226dc0a1828680332e0c5be8b81163a01e4001801916fe002406c898b07c2009400788a30a0a2ddc1518497010e286c1458007174e1f4451b810d10760bfc25b8163190218bc48b872d15062cec12085b30fba305c55680550b7a2ae4561880f04c2072c1e78918804b2e0450d8b83163a13d452e890b004a26f43d540d385d208541298055014e1a7a068c5f101ad026e18187890a86124441c8791102e23ac23e895f049618b42d988770c62029c29b83330972026a063c8390f22226c0638be90c2d012e1c58f1f0f923e347be84210095032e46f8ac90f25012e639804a818f2d0c41c8713060102f65c08b1d1072227438e81d912d62bf2042cb77134e34a46f3808481572ddc24e8893014a228c1e1862f15ee141419482db0156208a059c3e901c902be48981bd03e6096202fcf8d0842017a04ecb830c4e08b42a683bf09aa0272050c7d11aa60c3204ecb83045a189c34583c10a9901e617a8b8080bf3cf403780d313e2096a022cf191e062e04440829501a217e2013c9411a2500865c186210fae08040bc83bf0b3d0026004802110822e044bf8b1d1d622df400380450012009c07c8b7e808b1f0449c891b17be2f342128b770e6e1cd44588d1703ee269c18886ef04ba21a46cd8b7f0b660cec6d68285170225fc5ef8d2903aa065439085b31d8e2dfc58e831110d2206c2108b771236109409b8f7d1f1a286c7818f3d1bfa182c55d83251e320d3418184ab171601e4415879f11e2073c36b863306d624bc0cb89f1008a06143c6862d09ea1ab41a584a90e3501164d0816b053e33c412f4027801200845c0897f16fa286c013884b0511009e5bf8009004221045c0897f163a2df450d865f004e00245bf8021097a2e044bf8b7d0f8a168c46f884103ca1cd439b8b1d06060aa41d38ac70599009e14581a5127215fc10f829914261314013849b179a1cdc5ab402790962ddc212894106061ef409e83ab051e191429f82e502c2014c56440218042011402f818f0516366c2108b830c4612d45bf87691f1a08b4004826f000e009c3e58b7d12722e0450d8f031d623cf46d681ff013a10243988451190a3c6407b8ec7188a123c324827508d2379c693860102162494084834f05060df40a68f7d0c3a1c8439384c313e21d440ce80e9045606e46398b6511020f14632860b04120d3204ecb830c4612d41168b7711460a8c24e80a5018e304444981270dc60e2409983290c921804307405f80422e0c02284b516fe1da4004826f004e1f2c5be8b81158e01ec2d987f300be2ddc15183b1014a119a02fc8c91272286c39886dd0f5229144be8c5c808b2dfc5c18021000e00240138b7d12722e0450d8477160e29546a1854716122604059402196fa009c49c8009015a2e0450d88330042151c19c816d115a28a408d81a7110500860038009004e2e0468b8b7f008a366c0108421170612d47c688df10661f2c5be8939015a3ac479e862106063b1c02f8b0912fa26042fe810b1bce3df404e873102420d4407588cb1462294444180a7112a1e7c461851d09ce00da04ecdad0c1637f400581d700ba18d4390881d069a20ac78c8b771a52127418584110c66029c1af81e880bf001c5be8eb1170200240138d1716fe00840228d9b08423e3449c8a1b1e7a1b745058737115a1cd402f8f7d1b5a182c6fe800b03ae017431a87210b2234a45bb89a701f60d344158ec71e32237c41987cb1702379c185863303d205f40c081851136084c1c7889504a21ab42438812808b3ac46d6860b1bfa002c68b81d700ba18d439088df10661f2c5be893917063c0c5c08f3d0c760cf42658ac703ca3b1c7be855500f6338c570834d105631940f18975015d008675880071b5a182c6fe800b004e002468b81d700ba18d439088df106609bc3e58b7d12722e0450d8f031e7a0c6c4228477117a2b7c583852910de3df46cd82b30a8e03ac56180551d8e16445bb8d291e32109434d89a701f60d34415803b098627c46f380f306d624bc4408021040d00ee02281e7168e1fd2013cb7f004e03e400440279702009c5c1865f16fe04b43b5813c804333c41ad80210139009e5be893916fe00245be8b811436284c46f8b83110e009c4e789d11401009e758860b000e36b45be8b8114361b740048d170aaa37f402e8d2916ee269c07d8de7032218cc5098a0b16fe2e0c763892f1e06075c31a834d06d6009c147853f060618841d5800b0e4220ac39a8737084a197c78c8941032e02f45c184bd0b4601e4310828f08423e345be8b810cbe3c0c79e803b055e05ac4408b650afa1d446788f1f163e355c0de80e9045602847cf8913027a3df409c8b2b0f8609aa05ec28b034a15fc0a982e502c2014c16c40bb9bce202a057c9a50e6a1cdc46f8b7d1702286c2c28ac700e224444858ac901aa) (ReplayFast.packedGroup 6 0x2c1dc862116fe003c4d1849108d212d418180d9063a005c427835908c611bc5c0823502e22df449c828b000e0ab419b88eb185218fc08987d103462ddc17889630cae011432b8621096a2e042ee897f026e308c1f48a610a0a0b6c255856509ad01160bc8c7f00420b4c27389b10b66166c30789170e9a32ac02a8047101e0b6c2dd8696801f002c25a800901b22dfc1dc8017109e0d64231846f170205c45be828b12ea006442b800f02f231fc3eb83c900961f441ec8045001203645bf800b0772005c427835908de2e045be89390e261e3c517830d0142242c69a8088808b2ddc46988ef0089012e5bf800b00122df400b884f01b20ee41ac846f000e006442b8b8112ea003c0bc87d7079208d4119893900962dfc005800916fa005c42780d907720d6423780070032215c5c08975001e05e43eb83c912721c4c3c786cb145e00b469a808910ea19cc48580e711fd012e5bb8d351a2600f401640458c1e0a4a01ec657037500b631084b5060608d4119859f1a260b4c27385b31a65003e00b800b0032215c0048b7f0922213c5c080d912ea0c0c1dc835908de08b45be80bd001d00665bf800b0012036400b822d02da213c5c08975096a0ee41ac846f046a20ec5be893905160ab419b88db185218fc0d189630cae074c4ef89dd13862714447889b001e01c40108ab915861a5200bc0170032002406c828b0cfe0ab437087e700162dfc5be893900472e041dc8491060612d431084690402268c208847f0a661c7443680a70c5a0b7400185050956230c4808a00802f002406c828b0cfe353c0d18a3d0dc21f9c0058b7f013a1f841528b7d077203640068359191a005a00cc00901b2002c145867f055a2e044ba8b7d096a1884100847f0e76031c007401788c605c400b87d9021e1804634860f043600b2007c00901b2002c14580d116fa2c745bf898b000e05b449c87b914ba297c0078b771a6a01e4011800901b2002c14580d116fe2df458e82170fde1ee43d28a5d14be003c5bb80790006286c49c8007109e0cb43f3813f0d160b8c0498b570a0a1aec36480190f3e245c2e685110cae02ac47440239672118c01e859f037e195c47481d3152a2ae456189dd04f6008a01ec00901b2002c14580d116fe2df458e898b042e1fbc3dc87a514ba297c0078b7700f2000c49c800702da05c43f3867f027e0aac14d88ef004606fc28882430d1617342cd858701261362011cb7d1436195c47481d303762ae45618a91124100664048a9104c9005e2318171045a036431184b5021e17fc30783290a6e025417f8116801702cc0038dad1706005c5bf801901da0c0c4d2883911be1fd431880090c5a029c5c0849108222e745b68d1703ae1e8c0118dfd00160174468803d0aaa338c1a6838d041a021c52e8f7d07c23c0c5998b3d1e321f2c5be817d015a032c5648d9b00b2109c0428eb111963b1c414836b125e1d3c2f2819719e20114025403d9706005c5bf8007016600640768303134a20e446f87f50c62002431680a7170212442088b9d16da297453583bb15de0f843e58b7d0f220a2c04d870d0f1a318c3668583147600f469c401797062df400c8b8101662d7c003883900122dfc248828b01b225fc49c83df190206d43d286310606021c0728017033e28f40b0806d04fa0cdc06b80c50a5a245c3168091014e01fa072cb7f17062e0441c8303190218c41ef87a512fe00240728b771a6a2df400c8b5f163a0ba414580d9068217d468082d511ce336417882df05b600d41d9407f80fe104a072cb8300322e040598b5f107200245bf849101b2001c47587f50c5a0c0c31880a70e1a29ac20883bb0d160f7c40d87a505c21f3c3668341042a01b45c5407f85d2015c41184e30fd20bb452c882500fe089417740b380122dfc2488303031e0394075800916fe2df405980f9031e039447187cb170621045c08b1d12fe24e439882bd190202b41a181f7172a256416588cb171e0b1452181d30dfa195c14382e1018103ae5bb8d350bf503965c18b8116fa02cc4208b1d131620bc38783e1139e270c52e814318c62302059c00916fe00641748b8317022df407280b307a60364145846b033e0d0458e849112fe0034230846d08c60c0c3178155096e10642fa8cd905e2195c16f82db03a60fa401a8031086a04140a3860e81cb0f4c06c828b08d6067c1a08b8116ee228c0db810d146e0b6c19682d719b21e940d740b39706262c5be8025970200941f0800e8033006449c8b7c80332e0c00c8b9c81572a4443c858880a3071c0fa4019970620e45be8b7f001200643e588df010e02b45c08b1d143632041ef83e114ba2b244628427198e232c202827303a61aac48887010dfa0b74124831080332e0c055801910722df45bf828b001203645c08b1d036a0f7c64083e10f4a18c4043830301662ddc028819f147a09f4469806d05560314298852d0122150429f810f00ae0ec432b8ac5020501460048b7f17062df400c80ab10722e041ef8c8107c206d40598b771a6a0c0c59e86310f4a124406c834112d617d406d8d010006239c16a850506b2014429b846d0cae23a42d6859b03a62ae456185b881672dfc181863114ba2e0450d8b1d0012124414580d90f1e23fc4ce8311007a1aec0c380db088e0edc1dd80b301fe2bbc5218267040a09f408f84f881b7)) (q (ReplayFast.packedGroup 6 0x2332014c15110a9008e3308b830cc6056c69789851ab9002e01085b3000a0024330866316fa2e045c18b1d00320a2c5bf84910606196c32780d90c5e063c0b78029088a2e741db83bb06822bbc1708d35005e2ddc0a5814f14860e540058b83163a008c4e18a5d17ae1a12005c00b078614140538917048209141f68b6d12e217541434029800a0024330866316fa2e043178b7f060605bc00c818f004216cc2488b83005a0024002864f0cb62dfc18184910042166c3308b7d170218bc0b78029004900b6032841905b6208c04b8987130a03041708d30805303645bb87b5014a0ec4217874c804b2e0c4bc802480472e0c0ad8d2f0046274c27a4023970618dc33b87cf01e900860118009000a2dfc18180190516008401a802d0922114c1db83bb15de053c014803f070900b60188b81000a0024330802d009e008401a800316fa0a2c5bf849106062e0c32d864f01b214dc4d18141007200f44758a8f08bd00f620880a70a5a1e7c41c8b1d0f66222c3688af9122227a407e403980122e040028661170620e41ef4031801200143308b8310722e043188c80805b00140048b7f06060f5c01080d90c5e063c396852d005a0024002864f0cb619845be8b81028214ec5bf803517062c7414580d912f203fc082844508c6043c1f4821b052e290c161823b0b3900b6013862f09220c0c20880a302ea00c2013c453076e0eec01c834080430084011c7a5001200143308b83170220e41ef4021800a00243308b8117062c741458b7f09220c0c32d864f01b200840138445173a008c41c890513c614dc209814100d2040a013c009000a19845c1802117022dfc41c80230bea18c46404023801200143308b8310722e045bf83030a0a14dc3188c8080430014004866116be2e0200cc00916fa001433187b7158e00642d983f08033001400486610cc62df45c0801916fe0c0c3d28b8309221edc5638b1d1072013c22b845b12fe0fc401889051a5a12aa00ccb8302b6012200bc2291d61003631782fb0826208c396400b886e104c0318061020d0016004800b0772005c00287cb00162dfc004800d16fa00640108491010e0c0c31080830f59008607180dc80332e045be8a1b001a005c00380050f9625d400c8b81000a0024006871f01b900664d2808d117a1c2c661400d800a2e0400b800b16fe0a2c004800d106600644fd89f3140a25d44bf898112fa01640f28491060618845be84690822106c05384b502f21534108842d0466213c13680211a6a009c04b84f309ce13fc24f8916804320cc5c08b770cea149403682dd17fe24444f481fc80330014003800d1702005c3e5800b16fe002404384b516fa24e450d80ad00322e040048b7f00160014006800716fa286c49c84b5002e1f2c4d2871116ee34d4007817908fe00841198235109e00b403c803d1a25006624883030c42008c2348411083608cc42780a7046e006449c8b810f961cc40258cc7084e25644df8a31165100665bb8d35004e195c04b81d300e227bc4f4817905ba06ec016400f9702126c50d89390f962d5c1c38737049100365c0800b045a003425a83ac801b2e04005822d0c46080400280170f962dfc00480d9031e021c25a8d5913562df449c80ad062a003c398871106860af466389590bea268c4658a3114a2028c5c7800d13da24ec32b8d1300ae068c0218328801f08b45bb82a3001d005e46f8004801f05c45bb8d35051618640cf83cb092e06dc45180d90ed2188c03384b50a260b6c30a859b0866027c077817505e100160058017045a00245bf884f1702036400287ef000e1e741dc835908de08d4119883b16fa124418e83030c4205e43eb805d0016005c116800916fe213c5c080d9000a1fbc1dc81790fae188425a8303063a0d64237823510762df449c84910516001c156833711d623b446d80190c7e27dc3e88b771346104400082f112c6029c32b804513621e7444f8adf17022df40078a051302080c29480c314f229ec5398ab9158609244478319171e0b744f386b680bb01744d18411014e169c2118a011502117410189bf117a0c3437e878f09f62ddc32b8d351a2501765c0822d107625d45a586e710ae21c41e4404585d20ec417982da801f2e045be89bf0fd6074c0dd8ab9158613bc4074005801203645bf800b0772005c427835908de2e041168b7d12721244145831d060612d4310800f08d2268c20880a7008a08dc00287b70fa21f3c3e3812b03ea01cc31083030822029c23484b510762df42ee805d0006141414985111046195c038407382f21f5c4df80030a0a0a4c48b882300ae0b6c2798072800b005c00580070c4200241dc8b7f09220c0c0078411014e011411b89a308d212d406c831d109e0d64231846f046a08cc116817116fa24e403f80170016001c310800907722dfc2488303001e10440538045046e268c23484b501b2213c1ac846308de2e04116823510762df449c828b009601740bc8c7f0fae01b416e8005122227a421f8c5b08820fa405880a90222047408289cd18a101fe5bb8d3502e6167c68982f10cae01c40bc8c7f005a0b4c02a859b0c1e0a6c6554071970220ec5be85dd12fe04dc58e805d0fd6000c26e858e80db2e040e1893313621e7c32b80370a3901765c0897f163a02f406d886d03f1012e00186cb0a0a12ac69940458012) (ReplayFast.packedGroup 6 0x2ce41508eb119761bcc3e4857d0ea2001c7be8c73003a0c3c31086ed0fae379c39d82c70721003605687cb02b205b4344805b151605dc005c8cb11be2e042e781d31216035442d885d1485001e0288b7c800b2df40018b7b00221f2c00287ad160e002c334400580062dec008813b16ee00145bf849d014a189c5c08b7d0f96311401083c3000e2c2435484b50ed2003449c8b7b0f9619a439b862701161d7421b829d18b9003600683b105b604a421b804d03a608bc0fd400580062dec0088b8116fa001400a813b1a2e04547138dad1a5207542aa837d143625d419c8a2d03da28a401881931a5620a40128d430e6a1cdc0708ec700263c0c7be860916ee269c00d80030db5006e6cd86cf0df2017c00b8de7031500160018b7b16fa004400287ad160e1b7a002c00316f6004409d8b7f036e2ddc24b80cd00262df425a8b8112ea286c0f689390f9602b431181710066000c5bd8b7d00222e045bf813b036e188c3b48b77092e033425a8975143607b43e580ad000a006c22b845b0896008c001813b16ee04bc0818069078d008e194850505b616cc02089170cae02dc3cf81d307e6089c2de401b804a000c5bd8b7d00222dfc09d81b70c4605c43b48b77092e033400984b50f96008c0148b7f00062dec00a801102762ddc3118023170218247138d2906fa004c6d681d5004a07c46958281071a345c2aa8de7134e2df401587231e063b1c37c806f000a366c0b884211f1a125c06684b51efa0b9c078802d002e0a841c58751033a03a411581b918e61f2400d86f318fe32f2014c3290a0a0b6c2d9859b091a245c03d84dd005e0f2c0268029024900ce6638669145a28a415688d7044e2e3c1bb80df03a60c1c194850501160fa432b859b0b5a245c020874d005e111c0814029847200a2017c3d118fe08fc1208432805b25d450d8dad1c4e062c01682c6805304d4099808f0e9a31a405c400580062dec39b8b7d00222e045bf813b036e188c5bb8497002612d44ba8a1b1272022c04c812f035a0324156875d107631742fb8001121613ec1f480050896111c3124013970225d40018b7b16fa004450d81ed015a00bc008800316f62e0438f862316fa2dfc3b487cb1082004c58e84b512ea286c0f6813b16ee02b40668497036e05c4019800316f6005409d81b716ee125c066871f0f9621040098b1d12ea2df450d81ed127202b439a873713fe0c4401488d91546190416782eb05a227642898695035a03c44858945055a0ac4430878d0d4e2a0c5ac83c88067331c3348a29079e0ab4113830706ee074c0a183290a0a195c014859b0b5a12340df82e10d3a10ca017cd4306721cd439b8a2900532dec3e588410622004c1fd8aa2804b000c5bd8b7d002224e43e586e900fa292c56486de8023000c008813b16ed00460018b7b0f9600bc052862700522df40018b7b0cd21cdc5bf8011093a00cc25e806b160e00945c08889107620f462e812b12161174295803903a60c142b685710826347401a82d4804b000c5bd80290cd22dfc01780150e6a1cdc0358b0715be12f424e80cf02760294313875d0a562e043fd857f004a2c244be812b075a0f743cc81570ae2015440881650d3e08640f04025805e2dfc00180290eba14ac0088b7d0cd200dc25e806b0ff62b7c24e8033019e04ec0528627007215c462283c10ba20ea425f86b302ba1e7c17b80248073000c5bd801516fa00bc01486690e6a1cdc2bf8b7f1702286c29587fb00d62c1c3e28adf097a189c1d786e305ca06840b086a11592057c0f0879f1216204447a81c4806f2eec0b4403588620872019c0030cd2178c06786a8805f000c5bd87cb170225d45be8a1b0052000c5bd802f04ee24e40f686e70cd22b24583883d17b2055c34480130b9e218a018c8d1016900be0358b7e805b23446d68e2703161d5c6cd40298006237c5bd40279d8e1be2012c08105b5003605f800c80470ac4252402180062dec06788df0cd100767c68421015d006e5b283b91e7900263a88c73033a06e400440199e3e2c7c195832f0de20e8c0d881cd039203a2005c00311be2dea004c22b01d1001e00188df16f5001606781028007002400286610cc62e0c0018a531682095433b4003801200143308b8316fa2e0401085b300061e9441c80228007001400480190516036400580350062000c22283b707762bbc01980fe8007001c004800516fa2e0401085b30cc22e0c01288390046006401b8657009e002c01a801d00362dfc2cd8663163a0a2c24883030cb6193c06c89a30822029c0138a5f14ba195c41c8003163a23ac3168029130e2be4520830d18c6222c36681231186203426e84ed0aa100a607e871d1535009e5bb804702620ecc193829b1a76316a012c00b000a00245bf80d9031e009c0048b7f001600143308b8109220c0c5c1802900122dfc00581b7000a19845be8b81004900a620c897f003200d45bf80210b360024002866117062e041458b7d0cb6193c33180d900ae195c0e98d3b028e03fc082846f1849002e002800908ae002c00480050cc22e0c41c8b810c623202005cb81000a0024330800b009e001c5be802116fe124428a8b830b6620e40118019006e195c2cd828b0606196c327809700ca268c48b88c305b601dc03a802d14ba23ac014878f062100b65bb802d1a7625fc0e9402d8536))) (q (q (ReplayFast.packedGroup 5 0x3cf476386f9032e27c43a8819d01d208ac0dc8c7316ca22041508a9f002e003c0bf400d80062dec00a8b7d000a20cc46f8757000e00043e581591516030c49c885116fe3c0c5c0830302762ddc24e8d9b063e389c0ef88cf0c1634a44d38dfd1a2e0c946218dad107e06541a687230842188425a8f7d1f1a1a244658177015a3c644bf83111d8e18dc55186f915c212ac59981970bca14fc3a78881001e0e2c0bf8751002e3c7c3e48c730372066407481ab1f3e244c18786f10a450006002860b1bfa000c5bd80151c4e0004621800d134e04ec18b400d800a182c0018e270002310c5bd80151bfa349c1be8de710390006001800102762dda000c0071e32000c5bd8015000a1d5c6cd831f1c4e077c46789a71b5a20fc68b813b1a52065469587231e061f2c5be8b81143607b40008adf1066237c45e803b09862dfc4358887093a02043f7800d1efa182c6fe8de706162ed40138881071600440038621097a000c5bd8015000a237c4198b7d0772016c37689a301a61f5c4df40119e7a3ac456f8b81117a00ec3f78f031e32182c6fe8dad04523c7c3e480190642007c0848ec7197500060018b7b002a00143ab8d9b063e389c0ef88cf134e36b441f8d17027634a40ca8d2b0e4620cc5458b7f11be1f2c4358159000e12742958887001a3df47818b811e3237f45be8f8d07560a3c31084210606250429f8541076200443108b7b10661d5c080857f1702237c4bf800105ca06840b08053081d00460088541093a2684651889b008e2a4c44a40118986003c0bf802711020e2c3a880110cba3cf45b28c73003a2c7c78f82291d6100467c680110606168c31084bd07720cc437682d3115d004679e8eb116ca08a46398ce70039003e5c089f505ce073a005c86d0e3a267a000cb7b10662a2c46f82d514b60004053840f17fe1e5c0058650801b000c006813b16ed00360018b7b0eae15fc5be8b81122a286c003883316fe1f2c08089390ff21b7c55f81c7051e2b244f2894109e200040d481dc80172bec491400780062dec00288df10662df400380ad0f9605640b68689151605dc5c089750015001e0038b7f000a000c5bd883316fa2e0419c8887139e2744491400780062dec00a8005000e237c419879d0c2e26945be87cb170225d450d8b7b11be20cc344885b10ba22f40f74007800a000c5bd88df10662df40068f8d16fe00140018b7b002a26943ab8d9b063e237c419860b1bfa2df46d68e270662168c32e84c70f9604ec0ef886b00b619a45bb8d291a2e20fc46789f9134e06541928b811e06003c6958c430c121c8c76386f900de10842bf817b017615d45da8c59002e) (ReplayFast.packedGroup 3 0x2e0450d800d001e0ee42fa805b0012104422580a70e72141425588c301a6202440888950366216c42e81ee801300340018b7b002a2df4002883311be1d5c00380010f96056454580c3127221445bf8f031702366c18f8e2703be233c305813b1a522ddc4d38dfd1a2e0c946218dad107e06541a68723084218847be8f8d1e320ee402d89a302f23ac46f387d706d60c2c0058197176a0c8411486f30de20a84338838b0011003e7818b8100062dec00a815916fa1f2c4198a8b01860c0c09d8b77093a1d5c6cd831f1c4e077c467860b1a52269c6fe8d17064a310c6d6883f032a0d34391893910a210847be8f8d1e32)) (q (ReplayFast.packedGroup 2 0xc54580070cee1a3c4c9899507ea1ebc33388650d11001e545815906210016003800518822de41ef8b80800f00245bd8a5d14be3104564800680132dd40018b78800f2dec46f890316f500165ba8b7900032df40018b7b002a001441988df000e00043e5813b0dbe1a245bb80cf096a18845bf849d0606) (ReplayFast.packedGroup 1 0x300022de2001cb7500062e0a000c00116e9000e0028b7b00062de2002c8df109a00145bc8b750002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800080040000080800010000000000000a0009010000010200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800080040000080800010000000000000a0009010000010200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800080040000080800010000000000000a0009010000010200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 76, 84, 87, 101, 103, 156, 175, 183, 206, 219, 235, 250] 0x4000800080040000080800010000000000000a0009010000010200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j13.mp hpred)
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
    exact (j12.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j6.mp hpred)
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
