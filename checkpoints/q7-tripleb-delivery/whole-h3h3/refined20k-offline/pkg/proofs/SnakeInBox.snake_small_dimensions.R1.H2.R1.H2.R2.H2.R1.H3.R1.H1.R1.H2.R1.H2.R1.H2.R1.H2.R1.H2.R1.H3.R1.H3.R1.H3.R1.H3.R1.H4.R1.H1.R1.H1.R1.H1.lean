import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x16ced229c)) (leaf 0x17e2dc53897)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1f636c698cb)) (.fork (leaf 0x2022043c861) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1da374688cd)) (.fork (leaf 0xf61b435863) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17e2844f88f) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xe61ac31823) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ea39462865)) (.fork (leaf 0x1aa2744a893) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf61cc31853) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1857032aa)) (leaf 0x17e2f45d8ab)) (.fork (leaf 0xc217c2b84f) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19a2744680d) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe21bc3584f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1822844e821) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ce19c23827) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13e2744d88b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1b235c69857)) (.fork (leaf 0xea1942a835) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x7506a)) (.fork (leaf 0x1e22c456891) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 53 7 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 60 7 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1776e75cc)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1b21e42c857) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x11e23445883) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be3446784f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14227c4e891) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ca324628c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1b235462895)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x2023fc778bf)) (.fork (leaf 0x17a2c45682d) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x2bd)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe619c32863) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x2023846c8a1)) (.fork (leaf 0x11318f) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e234467851)) (.fork (leaf 0x1021c437831) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1d234464889)) (.fork (leaf 0xf21a433849) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x103145) (leaf 0x1da3946686d)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f23646b899)) (.fork (leaf 0x106a0b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1e62dc598a3) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 56 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(start h 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x172ede2a0)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xb215c2a819) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x18624c41803) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1da3344684d)) (.fork (leaf 0xde1ac2582b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x19631461883)) (.fork (leaf 0xd219422825) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b235469855)) (.fork (leaf 0x1e61cc31833) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1622b45582d) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x18bf102ae)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1021842f859) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1be33c4f85f)) (.fork (leaf 0x19e27c4788b) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1a233c66891)) (.fork (leaf 0x1de1bc3584f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x3e83f07c0f51e43505a074)) (.fork (leaf 0x16629451883) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe21a433865) (leaf 0x11d88a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23a472869)) (.fork (leaf 0x1762744d81b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1dc39857) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11620c05803)) (.fork (leaf 0x1762d459893) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 55 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 62 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(low h 122 [121, 124, 126, 106, 90, 58] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17e6f52a6)) (leaf 0x1722dc54839)) (.fork (leaf 0xc21742a81d) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1fa3746a89d)) (.fork (leaf 0x15a2744688b) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1be33c6384f)) (.fork (leaf 0xda1ac2682d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1c22844f891) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ca354668c5)) (.fork (leaf 0xd219c23827) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1b22644b889) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xea1cc32835) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xe615429843) (leaf 0x87)) (.fork (leaf 0x1da2f45682d) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1822f45689d)) (.fork (leaf 0xe619431823) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e639471863)) (.fork (leaf 0x1a228448889) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ae35469893)) (.fork (leaf 0x1e61ec3a873) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b633c658c3)) (.fork (leaf 0xf21a432849) (leaf 0xc658523e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1de39c6786f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1021f43d875) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xba1540e815)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 58 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x16fed829e)) (leaf 0x17e2dc4b837)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x12622c41803) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1ba3346284d)) (.fork (leaf 0xde1ac3184b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea3cc71873)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x2023045e8b9)) (.fork (leaf 0x1ca19431845) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1aa2744c895) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e636c698c3)) (.fork (leaf 0x1e61ec39853) (leaf 0x128820))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1887092ac)) (leaf 0x17e2ec5589b)) (.fork (leaf 0xbe15c2781f) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x11518d) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xde1ac3382f) (leaf 0x12589a))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1101a1) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ce33c638c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1d239c64869)) (.fork (leaf 0x1b62744d893) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ae34c63857)) (.fork (leaf 0xf21dc39857) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2402803004003004)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 54 6 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 61 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x17aeee2a4)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xf21642a849) (leaf 0xba15426845))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1c23746689d)) (.fork (leaf 0x19623c45883) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x19e32c6384f)) (.fork (leaf 0xda1ac3282d) (leaf 0x123816))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1822844f899) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ca31461845)) (.fork (leaf 0xd219c31847) (leaf 0x11a804))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x111197) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ea3746a855)) (.fork (leaf 0xfa1d439865) (leaf 0xeadce252))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023e478881)) (.fork (leaf 0x17a2b45282d) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17a2ec5689d)) (.fork (leaf 0xd619431843) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ce394718a3)) (.fork (leaf 0x16224447889) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0xee1d439863) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d21a433829) (leaf 0xc4581300))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x10e1ed)) (.fork (leaf 0x1ba2f45089d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1b235464859)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1722d452835) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 57 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1518f2)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b21842c857) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x19224444809) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be344678c7)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x122814))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1e638c59873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1c632c61883)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ee39c718c7)) (.fork (leaf 0x16e27c4c897) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea35469855)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x110a1f)) (.fork (leaf 0x15a2ac5282d) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2b5)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1021842c821) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x2023846f8dd)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1bc2782f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1f23dc798d7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1d232463889)) (.fork (leaf 0x1d21a433865) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1e23b4728ad)) (.fork (leaf 0x17627c4d88b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1dc33857) (leaf 0x12d82a))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x12222408809)) (.fork (leaf 0x1762dc598a3) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 56 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(start h 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x181efc2a8)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x15a2744888d) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1de37c6784f)) (.fork (leaf 0xda1942682d) (leaf 0x124818))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1422744c821) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xce18c23827) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1722844c889) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21d432855) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x6704e)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1c61ac33863) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ca38c52865)) (.fork (leaf 0x13a2644a893) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b635469853)) (.fork (leaf 0x1e61ec3b873) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1722a453889) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x1da3346588d)) (.fork (leaf 0x1d21a432829) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x2023c4778ed)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f63746d8cb)) (.fork (leaf 0x1021fc3d85f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 59 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x14f8ee)) (leaf 0x17e2dc53837)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1422741081d))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x20220438861) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1da3446684d)) (.fork (leaf 0xf61b43582b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ee3d479873)) (.fork (leaf 0x17e2844f81f) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x2023045f8b9)) (.fork (leaf 0xd219431845) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1aa25449815) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b635c69853)) (.fork (leaf 0x1e61ec39863) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1762b45588b) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x15687c)) (leaf 0x17a2ec5589b)) (.fork (leaf 0xc217c2781f) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x10e18d) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfe1bc35867) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1b627c4e89b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1be3646b857)) (.fork (leaf 0x1ea1d432835) (leaf 0xf15db256))) (.fork (.fork (leaf 0xea15422815) (leaf 0x2102202402803004)) (.fork (leaf 0x1e22c456831) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 54 1 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1528f4)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc21642a849) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15623445883) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1a233c4784f)) (.fork (leaf 0xe21b43582d) (leaf 0xd259d338))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c22844f89d) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de39c53867)) (.fork (leaf 0x16e27c4b817) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xf21d439855) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17a2b45288d) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x63e)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xce19431823) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1e639c728e3)) (.fork (leaf 0x12223c46889) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1c234466851)) (.fork (leaf 0x1021c434831) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d21e434867) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1c23646a899)) (.fork (leaf 0x1021e434859) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x13a2340e80d)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(finish h)⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x173ee02a0)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xc21642b849) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1c23746d8cd)) (.fork (leaf 0x13224444809) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a233c658c7)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xced96242))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c631461883)) (.fork (leaf 0x1ca1d432825) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x13e2644b893) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1aa34c62855)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1f636c5d87b)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x18ff1862e)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1021842e851) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1141df)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1c2344678c9)) (.fork (leaf 0xde19c2782f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1141f5)) (.fork (leaf 0x1662ac51883) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0xd219c32849) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1d239454869)) (.fork (leaf 0x17627c4d893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f23646b8d5)) (.fork (leaf 0xee1cc33837) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x14620c11803)) (.fork (leaf 0x1e62d4598a3) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 55 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 63 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1548f8)) (leaf 0x1722dc4c839)) (.fork (leaf 0xfa1742a84d) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1fa3746689d)) (.fork (leaf 0x13a2344580d) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x19e31c4784f)) (.fork (leaf 0xe21b43282d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1822844e899) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ca35462845)) (.fork (leaf 0x1ce1bc33863) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1722644a889) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xea1cc2a835) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x4f01e)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xd619c31843) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1e639c718a3)) (.fork (leaf 0x1a625c49883) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61d439863) (leaf 0x12789e))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b633c6584b)) (.fork (leaf 0x1d21e434865) (leaf 0xc758723e))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x114a27)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ba36c698cb)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xea1541a815)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x150870)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xb215c2a849) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x720d419825) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x18622c41803) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1da3746684d)) (.fork (leaf 0xf61bc3584b) (leaf 0x121892))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x202304588a1)) (.fork (leaf 0xea1a432825) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e636c69853)) (.fork (leaf 0xe618c29833) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1161ab) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x15787e)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xfe17c2b81f) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19e2444788b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c2344678cd)) (.fork (leaf 0xfe1bc3582f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14e29451883) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1b62744d88b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ee37c6b857)) (.fork (leaf 0xf21dc2b837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1538f6)) (leaf 0x1822e45b839)) (.fork (leaf 0x1b21e42c855) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1ba3546689d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1de33c6588f)) (.fork (leaf 0xfa1b43584d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xba13425845) (leaf 0x1f23d4798d5)) (.fork (leaf 0x14227c4c821) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ca334648c5)) (.fork (leaf 0xee1a433827) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1422644b889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ea3544a855)) (.fork (leaf 0xfa1d439835) (leaf 0x12a824))) (.fork (.fork (leaf 0xae15429813) (leaf 0x85)) (.fork (leaf 0x1da2f45688d) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1c61ac32863) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e6394718c3)) (.fork (leaf 0x14224446889) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf61d439853) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b6334658c3)) (.fork (leaf 0xe21a432829) (leaf 0x11f80e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23646a859)) (.fork (leaf 0xfe1ec3986b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xde13c1780f)) (.fork (leaf 0x16a2944a835) (leaf 0x14d8ea)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x176ee65ca)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1b21642b849) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19226444809) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1de37c688cf)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ce38c638a7)) (.fork (leaf 0x16e27c4b893) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2023f46e8bd)) (.fork (leaf 0x15a2ac4682d) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x2b9)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x2023846e8d1)) (.fork (leaf 0x11018f) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1c234467851)) (.fork (leaf 0x1021c437869) (leaf 0x12681c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1b232462889)) (.fork (leaf 0xe21a433829) (leaf 0x11e80c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c23646b859)) (.fork (leaf 0xee19c2b837) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x15222414809)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 56 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(start h 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1558fa)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1ba1742a81d) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x19a2b44888d) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de33c4784f)) (.fork (leaf 0x1da1b42682d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c22844e891) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1131c5)) (.fork (leaf 0x1ce1bc33827) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b22e44c889) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xfa1d432855) (leaf 0x12b826))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x72064)) (.fork (leaf 0x1822c456891) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe619c31823) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1aa2644a893) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e635469893)) (.fork (leaf 0x1e61dc39863) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x2023e4748b9)) (.fork (leaf 0x1d22c454889) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba344668c5)) (.fork (leaf 0xf61bc3686b) (leaf 0x120810))) (.fork (.fork (leaf 0x105147) (leaf 0x2023c4778d1)) (.fork (leaf 0x14227c4d897) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1be36c698cb)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xee15c1b817)) (.fork (leaf 0x1ee2e45b837) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x14f86e)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1b634c6589b)) (.fork (leaf 0x2022043c841) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ba3446684d)) (.fork (leaf 0xf61b43584b) (leaf 0xca58d240))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x14227c4781f) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1c61cc35863) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b635c69893)) (.fork (leaf 0xf61cc31833) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1762b4558a3) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x185703604)) (leaf 0x17a2ec598ab)) (.fork (leaf 0xc217c2b81f) (leaf 0x20238440861))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe21bc3582f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1c22844e821) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ce33c648c7)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xba56d236))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1e23a473869)) (.fork (leaf 0x17627c4e89b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ea1d432855) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb215422815) (leaf 0x79072)) (.fork (leaf 0x1622b448831) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 54 0 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 60 7 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x152874)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1b21642b819) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ba36c6689d)) (.fork (leaf 0x13623445883) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de3446788f)) (.fork (leaf 0xe21b43584d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xa213425845) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1822844f89d) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1aa334628c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ea3646a895)) (.fork (leaf 0xf21d439865) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1da2c45682d) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x2bf)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xce19431843) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x11518f) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1a233c48851)) (.fork (leaf 0x1021c434851) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1d236464889)) (.fork (leaf 0xf21a433829) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1da3945686d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23646b859)) (.fork (leaf 0x1021e43b869) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xba1340e80d)) (.fork (leaf 0x1e62dc59893) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(start h 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1736df2a0)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1b21642b855) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1c23746d8d5)) (.fork (leaf 0x18628c41803) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf61ac2582b) (leaf 0xce595242))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1a631461883)) (.fork (leaf 0x1ca1d432845) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1de3a473867)) (.fork (leaf 0x10f195) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1aa34c62895)) (.fork (leaf 0x1e61cc29833) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x17a2b4558a5) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x18c7112ae)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1021842e859) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x19e27c4780f) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1a233c66851)) (.fork (leaf 0xfe1bc3382f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x10e1f5)) (.fork (leaf 0x15629c51883) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ce33c63847)) (.fork (leaf 0xf21a433865) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1d239464869)) (.fork (leaf 0x1b62744d81b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xee1cc33857) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12620c09803)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 55 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 62 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x154878)) (leaf 0x1f22e45b899)) (.fork (leaf 0xc21742681d) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ba3544e85d)) (.fork (leaf 0x19a2744688b) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1de33c6388f)) (.fork (leaf 0x1da1b43584d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x14227c48821) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ca33462845)) (.fork (leaf 0xee1bc33863) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1422644a889) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ea1d439865) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xe615429813) (leaf 0x4e01c)) (.fork (leaf 0x1da2b44682d) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17a2d45689d)) (.fork (leaf 0xe61ac33863) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e639c718c3)) (.fork (leaf 0x1a625449883) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b6354698c3)) (.fork (leaf 0xea1cc31833) (leaf 0x12781e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b633c6588b)) (.fork (leaf 0xf21a432829) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1101d9)) (.fork (leaf 0x1021f42e83d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x13a2540e815)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1706d929e)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xc21642b855) (leaf 0xda19416825))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x14622c41803) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x19a3144684d)) (.fork (leaf 0xde1ac3182b) (leaf 0x121812))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x13e25c4781f) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x2023045c8a1)) (.fork (leaf 0xea1b434865) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1aa2d44c895) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61ec39833) (leaf 0x1288a0))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x10f1ab) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x188f0a2ac)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0x1be17c2b84f) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1be35c6789f)) (.fork (leaf 0x13e2444788b) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1a233c668c9)) (.fork (leaf 0x1de1bc35867) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1141a1) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x19e31c61847)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1d239c54869)) (.fork (leaf 0x1762744d88b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ee35c69857)) (.fork (leaf 0xf21dc33857) (leaf 0x12c828))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x640a813024043084)) (.fork (leaf 0x16e2d459893) (leaf 0x14b866)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 54 7 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 61 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x153876)) (leaf 0x1822e45b899)) (.fork (leaf 0xf21642a819) (leaf 0xda19426845))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1962ac45883) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1de37c678cb)) (.fork (leaf 0x1da1b435865) (leaf 0x123896))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1c22844f899) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1aa334648c5)) (.fork (leaf 0xde1a433827) (leaf 0xb4561234))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13225c4a889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ba3544a855)) (.fork (leaf 0xfa1d439855) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x5)) (.fork (leaf 0x15a2944682d) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xd619431823) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ce39471863)) (.fork (leaf 0x1a224447889) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1101d1)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x19e3346588b)) (.fork (leaf 0xe21a432849) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x10f1ed)) (.fork (leaf 0x17a2844e81d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23646a899)) (.fork (leaf 0xfa1ec3986b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1722d44a835) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x176ee62a2)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xf21642b849) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x15226444809) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1a233c6388f)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x122894))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1e634c59873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1c634c61883)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ee39c71867)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1da2b45588d) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x2b7)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x10218428821) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x2023846f8d9)) (.fork (leaf 0x10d18f) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1c234467891)) (.fork (leaf 0x108a0f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1a232462889)) (.fork (leaf 0xe21a433849) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1b627c4d88b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1322240c809)) (.fork (leaf 0x1762dc59893) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 56 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(start h 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x15587a)) (leaf 0x1822e45a899)) (.fork (leaf 0xfa1742a81d) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1c237c6d89f)) (.fork (leaf 0x19a2744888d) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1be33c4784f)) (.fork (leaf 0xfa1b42682d) (leaf 0x124898))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1822844e891) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x10e1c5)) (.fork (leaf 0x1ce19c31827) (leaf 0xb8569236))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b22844c889) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21d42a835) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x6a054)) (.fork (leaf 0x1622b454831) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe619c31843) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1da3a472865)) (.fork (leaf 0x16a2644a893) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e6354698c3)) (.fork (leaf 0xee1cc31833) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x2023e4748d9)) (.fork (leaf 0x1722a452889) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x19a32c4684d)) (.fork (leaf 0xde1b435863) (leaf 0xc8589310))) (.fork (.fork (leaf 0x104147) (leaf 0x2023c4778e9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1021fc3b86f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x13e25c0f817)) (.fork (leaf 0x1722dc53897) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x16f6d729e)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x20220430841) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1a23344684d)) (.fork (leaf 0xf61bc35863) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f63d479873)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x2023045f8a1)) (.fork (leaf 0x1ca1d432863) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x16a2744c895) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e635c69893)) (.fork (leaf 0xf61cc29833) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1762b45582b) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1568fc)) (leaf 0x1f62f45d8ab)) (.fork (leaf 0xfe17c2b84f) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1be36c6789f)) (.fork (leaf 0x10f18d) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xde1ac3384f) (leaf 0x12581a))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3403805089e13826048020) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ae33c638c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f23a473869)) (.fork (leaf 0x1762744d893) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ee35c698c7)) (.fork (leaf 0xf21dc39867) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x610a212422843084)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 54 5 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 112, 16] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x17a6ed2a4)) (leaf 0x1722dc5a839)) (.fork (leaf 0xc21642a819) (leaf 0x20230440841))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x15623c45883) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x19e32c6388f)) (.fork (leaf 0xda1ac3284d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x14227c4e821) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ca354628c3)) (.fork (leaf 0xee1a433863) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee39c63867)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ea3746a895)) (.fork (leaf 0xf21d439835) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x106151) (leaf 0x2023fc60881)) (.fork (leaf 0x1da2f4568a5) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xe61ac32863) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ce394718c3)) (.fork (leaf 0x14224447889) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e234466851)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x19e334658c3)) (.fork (leaf 0x1d21a433849) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x1422744d895) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c23646a859)) (.fork (leaf 0x1021e42c839) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xda1341680d)) (.fork (leaf 0x1e62ec59893) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 57 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 2 (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x151872)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xc21642b819) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1c23746d89d)) (.fork (leaf 0x15224444809) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1a233c6588f)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xcf597242))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1e638c69873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x19631c61883)) (.fork (leaf 0x1ca19422825) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1de39c71867)) (.fork (leaf 0x16e2644b893) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea35469895)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xc214426849) (leaf 0x10ea1b)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2b3)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1021842c851) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x116a2b)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e2344678c9)) (.fork (leaf 0x1de1bc3382f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1c62ac51883) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x10d1c7)) (.fork (leaf 0xd219c32829) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1b627c4d893) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1b235c6a899)) (.fork (leaf 0xee1cc2b837) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x18620c21803)) (.fork (leaf 0x1e62d459893) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 56 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(start h 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1816fb2a8)) (leaf 0x1f22e45b839)) (.fork (leaf 0xba1542681d) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19a2b44688b) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de37c6788f)) (.fork (leaf 0xe21b42682d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1c22844e899) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0xee19c31827) (leaf 0x11b806))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b22644a889) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ea1d439835) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x5702e)) (.fork (leaf 0x1822c4568a9) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xd619c31823) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ea39471865)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1b635469893)) (.fork (leaf 0xf61dc39833) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x112a23)) (.fork (leaf 0x15229c52889) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x19a32c6288d)) (.fork (leaf 0x1d21a432849) (leaf 0xc758730c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1161ef)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1021fc3d86f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2e45b897) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 59 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1508f0)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xf21642b855) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x720d419815) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x14624c41803) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ba3344684d)) (.fork (leaf 0xf61bc3582b) (leaf 0xcd593242))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f63dc79873)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ca1d434865) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1aa2744a815) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b235469895)) (.fork (leaf 0x1e61cc31853) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1622b45588d) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1578fe)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1be17c2b81f) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19e27c4888f) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e2344678cd)) (.fork (leaf 0xde1ac2782f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x15629451883) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ae31c61847)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11d80a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1e23a472869)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1dc39867) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762d4598a3) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 62 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17def42a6)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xc21742a84d) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ba3546685d)) (.fork (leaf 0x15a2444688b) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1be33c6388f)) (.fork (leaf 0xfa1b43582d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1822844f891) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ce1dc34867) (leaf 0xb5563234))) (.fork (.fork (leaf 0x10813f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1722644b889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xea1cc32855) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x7)) (.fork (leaf 0x17a2b44682d) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17a2ec4e83d)) (.fork (leaf 0xe619431843) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e6394718a3)) (.fork (leaf 0x1a224446889) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf61d439833) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b63346588b)) (.fork (leaf 0x1d21c434865) (leaf 0x11f88e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1b23544c859)) (.fork (leaf 0x104a07) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ea2d44a835) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 58 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1776e72a2)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xf21642b819) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1922a444809) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be3446788f)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xd159b244))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14227c4e899) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1aa324628c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ce38c63867)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba3646a895)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x129822))) (.fork (.fork (leaf 0xe214426811) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1da2b45582d) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x2bb)) (leaf 0x1822f45d89d)) (.fork (leaf 0xd619c32863) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023846e8a1)) (.fork (leaf 0x11218f) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e234467891)) (.fork (leaf 0x1021c437851) (leaf 0x12689c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1b234464889)) (.fork (leaf 0x1d21c434867) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1da394668ad)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1ee1dc33857) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x19222424809)) (.fork (leaf 0x1762dc59833) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 56 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(start h 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x184f022aa)) (leaf 0x1f22e45a899)) (.fork (leaf 0xfa1742681d) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19a2b44e88d) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21bc35867) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x14227448821) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0xb956b236))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1d239c72869)) (.fork (leaf 0x13e2744d893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1b235c69897)) (.fork (leaf 0xfa1d42a835) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x73066)) (.fork (leaf 0x1822c456831) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe61ac31843) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ea3a472865)) (.fork (leaf 0x16a2744a893) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61dc39853) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1d22e454889) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1a23346284d)) (.fork (leaf 0xde1b43584b) (leaf 0x120890))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023c4768e9)) (.fork (leaf 0x14227c4b81f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x2022043c871) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x4207c0e81b)) (.fork (leaf 0x16e2cc53897) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 60 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2eda19ac00917122bbc5b08ba4865f250c6438946865729cc53a81ea865325444a5820e864f2d9c5e143258dea2eca189ca3714822f3a188cb8d061d0c2e4e9830a861f286c5098bce861b06fc4da830b93ae083a184c6f917650c1e18b81e8860b2efc2338483177a2d3417f4303823604740f743018bae165217fc8af15762a1a17dc59505f30edc1da81e885ef25145dc41bf977626c40df89b4854325b415042f592da282a179c389071e07ba178d05520c909ce1398ebe85df09cc75e42ed84e63aea175c2731d710b9e1398eb6845308a46eb42e384523752170c2291ba50b7e1148dd085bb08a46e74237846e372216dc2371b8d0b6611b8dc485af08dc6e142d5846e3702121c2431b550b461218da8859f090c6d342cb84863692164c2431b450b0e0058d9a858309746a142bf84ba350215ec25d1a7d0aee12e8d3c857308e4690425584aa344215bc2551a1d095e12b8d0284c3095c680423599e6098411a8ce4856b098467042b397621962158cbad0c850abe5d782f8855b0b6c45a8bbc8553281c6468a0a854f2604150ca3f14090a1e3978731179d0a0e109868312ee19da13fc113176909e67688ed304ef234c17a8bb884e73acc0008eb484d307445db426592ea2eea12fc35b00520d8a12ccd191a3609463478bba8487367c10a8da0846f36f46df82338eea2efa116cdad181a36ba114cdcb04363732081cd8b1b1235746028d5e81fb35cc07e8d748017002c6c28d731aea089c005825b04ba36140818d331a863554005825d047236140818d871ad635b46ae8d5f1aa235041328d30844f351c6018d48820735d46b98d2917f634aa005c269020609746a2825b1a6e096469382551a2e08b41148233046e090c113800b20c64184653400b801632d2113c2271985090e1218ccc846f08dc66d4233846633aa114c22919f508b61288d088207097412d823904aa095c6ac8d5b1a8e35246a18d331a6a34a46958d231a22340c0818235045a338c6728cdf19a60544668410399e633b4677810304bd09a612e825b047235bc6b88d5d1abe098c6aa8d431a6a09966908d1917e6346a131cd5f1aba351c6008d4884c30984667821119a109861168cd284bf1c1c5da425d9a72085c69d425b84720964692423984b6097411c8235045a33d467b8cef19c6339466f8cd3029a334212ec2571a09096e12a8d1284b3096412b82511a0d096612a8d1484af33f40018cfe84ab342c1098d0c84a308a411c8cf8845308cc1148ce8846708dc1198cd8846f090c11b8cca8487090c128906120be3292128c00b1965090e1138cc0847308a411a8ce6845308cc1148cd6846708dc1198cc8846f08dc11c905f20ba328a11cc00b196108de1138cbe846b08a41168cd4845308cc1148cc6846708cc11a905d20b6328211ac00b195d08ce1138cbc845b08a4662822d0466416482b8c9c8467002c655422d844e32e2114c229045a416c82c8c9e845b002c65642299976089e5d78cb680172eac65440098012315400542258012314c00542238012314400542218012313c005421d8012310c00540078012309c0054005800a2f7c003421b800a2f740034217800a2f6c0034003800a2f64003400180022f5c001421580022f54001421380022f4c001421180022f44001420f97622eb45e541ef975e2eac5e441eb975a2ec45e341e997562ebc5e241dd9746002a0eccba10015075e5be800a83a72bf400541cb94ba002a0e2ca59001507064708006837f237400341af91b6001a0d6c8d9000d06ae44c8002834f225c00141a5910e002a0d1c779000d06863ab8002831b1d4c001418b8e9e000a0c4c6bd000d061e35d8006830b1ae400341838d6a001a0c0c6b3000d05fe356800682fb19c4003417b8cda001a0bcc66b000d05de334800682eb199c00341738cca001a0b8c62b000505b6314800282d3189c001415f8c4a000a0a8c6230005053631080028297001c30f80048293001c30e8004828f001c30d8004828b001c30c80048287001c30b8004827f001c30a80048257000c30980008253000c3088000821b000c30780008217000c30680008213000c3058000820f000c3048000820b0024303800a82030024302800a81ff0024301800a81ef0024300800a81e700242ff800a81c717ec00440df8bee002206cc5f30011035e2f380088197179400440c98aca0022063c561001103162af80088187157400440c188b6002205fc455001102f622980088177114400440b986220012052c30f000902861868004813f0c2c002409b8612001204cc3070009025e181800481270c040024091857e0002046c2bd0001021615c800881070adc00440818316001203fc189000901f60c3800480f7061400240798302001203ac17f000901ce0be800480e305ec002406f829a0002036c149000101ae0a1800080d3032c002406781920012032c0c70009018e062800480c3030c002405f8182001202ac0bf0009012605e8004808702ec002402f81720012016c075000900ae0398004805301bc002402780da0012012c02f0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x133e5938bc2899b2c8c5e144cb963e2f0a088c1111769043e0878bb48993165c5e144c78e2e2ed2262c2130ced130e38d8bb489631c445da42cf8e322ed215ec7131769095e38a8bb4844f0b3c1138d931b2a362c6c48103057a089c6c981031b12362c6ca87271aea35e46b182571a8e1b446a442bd9766048c5da8d731af2358c12b8d470dbe3522113c4b1057a35d46b98227057a35cc26284b10986095c6b28d4b0576119412c82b704c2122415a8cdd17ca337a262c2bd1ae612c45d98d5f1ac6130c12b42279aba358c11382568987351c0698d48863f287436782a8863b0c7418f81e889832f0c5b487dd087112fe5d988630d1a0c9225eca051916282a161cbc10a3a146c5ca82c289772edc0b581df03b512e65da82a500a6043a235c46b03d1045608a8bb4896f27944f58bce896b00ac0f74489891233c215ec2bd1af90f7e1ef902889670f7c81344b1857a35fa12cc2591a3911962328d2c895f00fc016835c895b0584040824c87233c941c88f26895739744138e5e89533da44ec8f6a894f39744168e5e893f090c22784998e1e044204cc35b01320d7224ac321140d123e74c82431d2d12367358e5d184a397a245cf2512a63c9a1cfc9e7179d0d8e5d980e917fe039a161c32114090afe2a88bb915e22efa15cc36317c60d7a02dc05b0ca62ed2155c51d186a1452131c30f141503b65d980f117c603b212ec54f0326148212dcb970c89090e12182ab176d090e4418bb484731a8c3884237873e2f0a116c165052606ca114cbbd08ce149c24d4119842218b207ec97712e607aa07acbb504fe2fe408c40d59412323c502400b845a122c114823704aa36ec12182bf0572002c11c825b04ba366c6c48d9d1a8e098c07a8d491a8e362c6c48d191a3603543738bb281eb348469a80fd1a92351c6c58d891a5234ac07a86fd176903f66a18d311a82355c6b580fd1b010ae615c8d510586040c6b342bf8586040c15f8d6b1b06002c6ce448b83363792116cdf71bea122c1168de6891709546db82db05c60b460cd8de284ab0b4424582bd1b06095415f8d6c8917366415e8d7d1ae635d46cb8d8b180e362215ec2551ad2359c1318257846a353212ac2350572354a11ac2bd0916123412a8257091208d2246c2591a3d122e2328d2e8913122c2448bb519da194c677448b97722edc677805d19d91226676805b19dd121e75280071d4d120e76f80051dc111f677683211ddd11ee23d8bb51f2e113c7ca447b9f2a0ea47cb44799ff214f47fd43df87be409421b902287bf0f7c5e14477a08a089482342c1a09a002482742bf8572355c160846504b634ca15cc2bf08ee096415c447788ca34c212ccd1904b22ecc04e8d1a833737646ed819b178109e613c8bbe88eb0d2c0f588f1140911ce72e828b1cbd119669480b71a55118e6c48d8b0e7e1ce410744619e3e3cc47998f251e4e3c6461c8f0e83ab18c437841d1976e074403881d488bf083c10b81ee88b723cc1b44459886e2c142cf445790462084194445592be2f3a229cbb9127e2524327844b041e255c5e7444b92aa112a228cfdd09de3f7a225c95b041d06be5de81c1035e2a1a223c6c10c6218b20c2cbb50d321c4c0c28816888b2ef45448c85151511064d78bba887b0e8c1cc81ee88773da47b589ed177510e65e18b1d19222c9221bc5b3086310c45de44358b362f0a04bc3fd012e100a218cb3b0b6e2f0a217cbb50e2a05fc216c721041d097e0fe81ff03d101ee1b1825f177a128c24d80a500f607ba215c6f7176510a60c9815d03be06e202dc05b176d109e5de852908d2126a212c48108fe07a2190cbc111ea0c845dc441b977626d464289b682ff2ed438a817f0e21104e179835c882326c45dd440f950a2ef2206c26d03dd102e14d884e88131cec39e8bce87f72af455c8ab71576083c39a83f98e6e2f3a1facfdd157e3f7a1f9c9e913de083a1f8ca0d18da283a1f7c24917de09321f5cbc10a3a30dc28b43e9947229145e7427b9cba09ec72f43e78d021bc21f2c7bf0f8a2f3a1f1cbb717720ebc2a7838306f60744049807103dd0d2e4c5834a87c323b40f543dfa046409459f8bba87bb21f43ee885287b721a442743d9977e230c1c68ac1158a2f3a1eac3b90d8a0f0a1bfc37f17710f4e7098e2884e339741388e5e87a31a6440b43cf98b61c6a1e6c8a3136d045e08b8bb4879726e45dd434d88ce0d321e4caad190e2ac21e3c7610eb10f168068221201d0f0e4748a0c87833f747ef8ac91596083a089cbb517ee044a1dfcb2119022c9a05bc0b70d4a2ed21decf431ea90eee7d0821d1f450eb681783ac876732541b443b18d9e2e3c42943af9772153c1bf4381870240e21d6c381206d0eae55c8ab7179d0ea6528844b17710e7e2cf8c1f0b290e565578bbe8727208440d438d977e2aac64d8aae87171afc33b43898ece083a1c3c2010b350e163678b8f14150e0e5db854f066d0e06819822320690dbe1b78bb486fb1f9c3f281ea86eb0cac58e43718ee62efa1b7c71118c61c4a0edc1db176d0da63628367948e28221b2c94d129e2f3a1abc277177d0d560c3820e869b2f0c100834c84eb397413a8e5e86a32ee44a08c89127d0c361868bba869b16c42ce434b931207aa1a4c7dd17850d0e2cc8bc2860f0c641834341967a2c7a19fc77303d50cee578833783aa) (ReplayFast.packedGroup 6 0x18dc08c461382ae063c22e461186ba30ac1b0460f97761a0c5a685d28c1b2ef45a688b10a910f1e3c183c68ba72eec45885d287271dc41c9460b841e0ca4461851a8c13299c53481ea8c0f1a644118605903631cc40b44e194ce1382301cabb157a083a300c251176517fe0f185fd807e155a270c8a70ac511ae2748c1909c111a6234846a8bf72da45df45f9816e1a7c20045f79786175c2a985f58412081c0f445f3978616c410184c88be32ecc149808f01d117be43d885b10a50a7e14f88528bd314e40b185e7836230540d945e583be078c0f745e3807e078c0db45e18526177e0ab81b2806f00dc0cf80308bbb1b5426245db94da29bc0f5436586ca20a419445d9943e2eea2eacf751eba3d1c7a645d39776286420845cf8a4e0c5427345cd9e963d7a2e5cf4b1eb5171e7948f3c8b8709e478a44879dfe3c5223ec48708f917067318e768ae7398c73e456988be39322b3ce391c99159671c8e5285bb0b74714419b83363812247cdeb1c09120e0cd8dfe85cf37ac6ff42d7856e123c79542b784f2120c78b427984f20adc16b82e71d9109e613c8f00856f122415b85691d1d122623c85671cf111e623b85651cc911de22f84891c9d117e22f84791c75117e16e84771c550b7616a82dd1c290b560cd82d51c01066e164819b1bd90e661d1895912c60e6422f446d94ae1922232ca570cc50f7e5cc865c85fb178417e4235846a15ca130c2351af209842368d90859308d416484651af50f161e283de88f711ec1ef456d878a15b22dfc47b0ad916f67ed8fea8b773f647f545b99fb63fa22dbcfd91fd116d67db8fc88b673edc7e345af9f0a0bb22d5cf671ef116967b28f788b3f3d9c7bb459d9eca3dda2cdcf431ead16667a28f548b2f3c8479a45959e463cd22c9cf211e6d16467918f368b1f0b8478542739d0609ca2c6ce8504e5160672d8e6e8aff3964737457d9cb639c22bdce311c89002e0058e208aeb002c70f45739af20b2211ac573046a353a2b9cd4b1ac90b0681e82c085c740ec16042dba07a4102168d03b2081089e1138e08856b089c703400b844e002c7054255856a37ba113c57305a20b8c16d822704aa36e22b9c2b51be515be15a8df0858340fc1604381a0620e021efd02107bd15b680f83de89674074259456ba03612ca1e2cff7078911ee7fa83c488ab3fc422a42ef9fde0bba176cf9305d90bae7c882ea87773e3c1dd847b1f350eee1dd8fa6891f3c4c241c2791df90b8676782e085bf3b3416f42d99d960b6223ecec705ad09e6173847d09063b1413c8ed48907120c771447d88fa3bc2139ce9504e50b2e74982ca85773a4415d44879d1a0ada173c56905ce121c745848f1d35121e2438ea88ad339d42b3ce610acb392c244ce3708f3389c23bce1105bb37f416ac19b1bd10b266c78260833711b40cd82dd05aa36c46c682c88337066c6ee446d9aee11966a58d6084b3337c12c42f199ba0962160c2f1058211dc82542c18582414a178c2f108ca11dc8244465858241421e2c3c5201611e480043c5878a405222ac455201211e47ff4455878a404a177c2ef200e11e47fe42ef878a4042176c2ed08f63e7a176c3bb1f550bae175847b1f390bae1dd8fa885c30b8417582791db90bae2418eea85c311f477c42df85be0b8413c8eda85c3120c77442df88fa3bda16cc2d905be09e476c42df89063b9a16cc47d1de90b5e16b82d904f23b5a16cc4831dc90b5e23e8ef284e709cc16b848f1d450b5e2438eb085970bbc165848f1d410b2e2438eae85770bb415d848f1d3d0aee2438eac856f0bac15b848f1d390ade2438eaa856b0ad417082271b6a0b6215ac19b1bc1098613082df05ae0b2c6d942618336377a12cc2bb08ca096415b8261056a1222229cbbf08da29ac5de444fa0060afc802444b9f163e2450f8bba87530ea42278bb48877207c5dc8823104a208422988c3041e193c4a1844b08a90bee5e185d705f5053e10a819d02de053a1cfcf691ed610ec1cf4563800223c4464889c8ac3084c33e86768abf084c3428676888f2efc3fc87f51551021e109808f010d02be10980cf015e021a204c211088d0f1e10a83c687f7084c059808687cf2adc55c840907f50ee65d986c707cd0e2e109838a86370c5418d82a717710c065e183b906010aae1558bc08abb1b843e882828ab7101c5fc84008ab32ecc3798c5f0611155e0da8c09036d044e0898116819b085c06645558b3a2f0a2a9c595178515462cf8bc2800f001c447454b80022272110c221160115265438bbc8a8f2aac5df454595662efa29fcaad177d088e1118b808a7b0014472453595522efa299cab1177d14be49f8bb8844b08942fa452b8de22eca291c6f31765147e4db8bba8a3b26cc5dd4335948a0cd2162c00105890cbe1978bb88a3725245dc4519928e2ee228bc941177114564a18bb88937126c5de445d842a053a10ec21d08b9140610d878089db084c04340e781ce2eca078c0f1176503a60748bb281d703ac5d940ef81de2eca018c2110061128e2518bbc893b12745de44a189422ef203bc00300ed13ae28e8bc089d3145c5e044e78a362f02272c5191781138e10a875889c3147c5e044df95122ef226eca8b1779136e5468bbc89b308945cf437b86f62ee226bcb21178513565928bc2801300245d244d3963a2f0a268ca831779))) (q (ReplayFast.packedGroup 6 0x1b3c5d9809d0dc6085437081eb177625d419580ef177625d436e86e3042a1b840f5841d0832108419586cf17661b945db8bb50a9e150c5dc805d179a158c15180f10c8a229c36f40f18efa03d2077c3cd0a3e176403d82ad0ac62ee42a78bb68187030c5dd89750dc61b8433b40c38dc21b8c5dd897501861d5c3e98b3d177e0cac5b48b2881871b3c5d9876f0dc6085437081eb0dba2ed43728bbb12ea07bc181803d01da03bc05e85d9018610840788541018a2ee45df832b0ac619141af40f1851e2f32061c6cf17661b8c10a86e103d62eec4ba87750cd62cf41e586450946032c06180f11799147e5de851f0c8a056c24d43cd977628641e6477d809a07ba3bdcbb90a9e2eda3bccbbd0cd6056c12347778006083a335c28f0cd51dd65dd88a7166e0f2a335cbbd02b6092425080d70cd51dbe04d80a105711db6466854a81e31b745da86cf17661b9414780f08cef08540f588ed176e153c5dc8bbf065619dc5dd4475854e28fc47984748ebb0aa45dc4759919a2efa3abc15308ba01cc12447558dba0f723a9c1570ea30a4c123474f8d9e288c503474d80b20f8a3a5c15b09350a6e14d82468e93090c3ee86228e8f00f40f7474582ce2eda3a1ca6516ce2ca23a0c29702ae009a39ec86110ce06d236fcbbd02aa08a236bc6e30695034e06986df1769195e7878bb91e5a3cbc216c48b1df6121a0fcc6d70cad03a6074805f01d507c67068e0f03e207e40f742cf8e3e10b203cc1b300f206d2090cbb504ae3184167411f91d2288c504405d823e04845e6405b80ba016c5dc437597862da41ba473782060b243608d728dd31b643c286510c290d861ac8c3506c11ade52386dd140919a62ec83a9141d198e10d820e889f28a451a8bce88972eec35b851c85e30bc422586e91e663d04796866884ab113c6fd8bb71bce1a4c12a8e031c2d16be178866288f70bc423d456f889616ba177c2f105dd0eee22583ba88fb113c2b742798cda11f212cc44f0cda096413c8f1a85b319b416c4479889e096423c8e7c85bf19b416f458f8cda163a15ac44f05691cc6227825483370964227819a844f113c11342b7889e19b412c82b68b870964227866d0b8515a622782590ad111de227825908ed0b5e12c844f0cda0b5c79e448384b2113c2414489889e0964244472f84b2113c23c8e7685bb113c12c82dc85ab113c12c82d48593113c12c82c88207113c12c810288bf113c12c845f1ca515ee005857a8b7f0bc42df43c585e20f122b6c2f10ad9115617884548b6b1ba42da45b38dd216ca175c44b05d50bb62258f8705d91cae3748fb28e531ba47da47258d8e1b2c0f540f19766047401d80f0804f06cc01381b88e472efc107860311860e5233bc8c90ced1c6e5b486ab966e1aaa38cc41f0e2f026c0f7471580820a4c2f443999e4a0e6479346b9943a1ae2389ce5d0512397a20fc417083e2f32388cbc30fba2dac26943879786175c1c347079b161c9c6c447058fba0f7443e8c7510991c0e2ec8a0c8dfb28fc5084251855a094420846f9813a104237bc8ef0deb286450346f3976603ac5f780ee8c97192c317811884db2f04298819309cd093e04a826d049d1bc60b180410a7206f2377cbb907223cc22dec2f11fae115c2de856d08aa1bb61c0856b075a1b9a375c81318ee204211ac87d0fb608d22bacabf177d002e227857500161a4c6fc400b856a002a374cbc11f5a114c7d7444f9b5a05946d742f1889e2f0212cc2f1008a0962373d04305811b6e36b869d098900d601a852902c606ca19fcb17162a14d20c2cbb50d3206144088651067d1b4e05b86a308011b066c581231b11015e0298057176a291c5dc46bf8dae1b6c0f546bd806a00c20a8c151029a12c235dc4c702ea12c235cc68d08211ade62f83ca885f2ed4107864f085d1ad65da871f0d32131a1c5c69d07151ace5198bba814f23240f54089814e0222358c72b0e522f3a357c52909d101fe03f81ee8cd33cfc7a98f610cd11ab62948bbc8d57299426b46a98d46207222bcfe71f963f421e8ce5d1062397a130c32908ae0f4211ac69d1021040e11a810304c11a9e7818f188d4b38343dd8e0e8d2b194420446939c1a079c70744239ed2108c7b546919f7e3f42347ce351c7916862d885a08d0b397441a8e5e87e73da41f98f6a827304e40f7467982c612820d1c8170346204233bc8a30a9502a605480cc8cd316ac2ea85af1f0216cc17586688ce3207c33846758ed22af4268462b904218aa09bcd8b1b1204dc09e81ee8ce7083c18588c1139d19c64128bce8cdf3d847b94089811213b2336cec10c8a3b0a335c0c3179919a62db8fb50cc6199e7e186659faa3f92331c5bf08aa0e042b582d1075a0b8a15ec17902fa0af2330c823041d197e71e8e5088d711ac5e0465d8cfe13121f5cbc10a520faa32ccbbb11622d3420846578d3e131232acbb3145a18fc5d9868d10e614aa2e2c0c9179910c62e284308ca725844ae8bce8c930afc2724645855a2eea321c2bf0a9e14ba316c53100820d6a315c771103118a645784d08c4f2f0c2eb823686cb0ca441783648c4b2cdc5e18437040210d2311c84d18ea214a310c53102c618840cc81b28c4314c40b182cd0c3a06ca30fc29710a518760cb81e88c3721ec44083aa8c3305fc12b817d0c050f261e48bbe8c2f1e143c181ea8c2b) (q (ReplayFast.packedGroup 6 0x2ffc088421d94322eea04dc6e3013507b60b284d080eb055c03d8b1916262c5c5848003042a2e542b885850af2162c2c48075020e1b8c5db819d029e11741198167177e29945de822905a6149c32281ef177600f42f186f70f0a026c3118705109e0fbc14d8879176a21ac37c8303009a176405e8bb911e611d4502828f093e151c05b8aed102a20dc1f44075832e01ec0018b950bd617b42b885850af2162c2c4807503da117411986e106362efc5328bbd0a4e139c15f838d11a22ee42a78bb683db0cac5df407588ba08cc58c8b13162e0ab43708bbf14ca2ef411482d30a4e12845dd807503de0dfc22e80751776149c16986e104660afc2e78bb909ce0b0c49586b7065a0cc419183a9176a2edc2018303029e013405b821d00ee157440a80c903da0a2c1f7437f871a0a3c1ab8bb50bf215742af829b0ea90ab61958bbe85170a2c5e6408381062f32151c759051f0d5c2ad427791e2152c46388cb0ab5069e37182150dc207ac5dd88a7177a056c15140d7864200b205dc1970526030a03dc5850b1601ec582853102ae065c22e823307922ee418a8533057e139a05cc61707b501ee0018b950af2162c2c485850fba01ea049c0930ab5026e0858107034d01ee0cb815708ba08cc03d8981162a2efc29f82770ab610045da80b7176e053c43e881080f72ca42fd406b851e2ef2001c7dd01722eec4ba8b950b0a0dfc0ab807b01722eec4ba8215172a15c42c2858b000612f437b8a19075207ac50382a906421244311806b00a206745db406b8922188c1218bb90e0a2ed45db819d0e99000e0ab80b9177625d45ca85850b160f2c04d80030bb2281c50582a906420ea40358bb9071e1c145da8bb7009a0eba035c1ef0e8a11740ce8bb68007026c5ca80b90b1616142b8807b02ae0f2c311806b177625d42f585ed0a0a0ab4001819d176d000e22e874503de000c05d8b3d10c2213c30b86830aba1a5c28e87f713d2104c3f840bb977625d41e5845d0e8a07bc01e8bbf079a149c05e8bb90552000c119862307de2edc0a7870510fe21e45da8303017620d441b8831061e083c4ab840a817717ec40a83c9016e2c245328705176a0134311887910fe035c5dd89750552284c50d8bbf079a149c01e80030486085424f8111140a0b0c05d832111e60afc2a1877906ba07ac1ec8bcd013a0e8c2af82810a3a1a5c4f6820f061e1ee411085010f2e1e9c4274505972a15c40ab8bbb12ea08a459b8bbf14ca05521bfcbb3063e28745dc8495032e0dfc2a78bb689472edc016874c86ff14c4273405184860ea4016cbb9176e01442a7837f005a0e0a248cbbb12ea065c22e849107de01cc3a982930946027459b85d289232eec50c8975167a1242209c765041d102e46189e90a790f365de8b3714ca0a3a04dcb950ae2055c5dd8975013608a459b8bbf14ca05521e5c197008214c42f041c5816a2ed2035c58b0b0a15c405c807b00d62c2458c8157172a07140ce8bb6838b07145dd897508ba2efc64b8bbd0a4e2eec24d84a101360ab403a8acb159207bc001820f13de1474225868b013a19f45d982470c2e102a0e2c19708ba2edc0b38bbf192e2ef4294849b0136178c0f7406d90c61a34295406b81722e542c2841301722eec4ba8b950ae216142c5806d0642144c5028a07038a286c03583cb166e0f321e5c155177d01ae4ba845d177e1f74035862280db02e45dd8975172a15c42c283cb177e01b450d8a130fba188c035406d8fba2eec4ba80b9172a0aa45dc8a0b07520f2c036862304862edc2a78705176a01641f183af005a0cda209c7dd177625d420982a91772281c1908197176e17ec2a78b2909ce2cdc356409d813a1802251cbbd0a52009c38b849a8923183c3418bbd082214a4156849a818714c40614413832e28745d980410a6217821e6c15b177901ae03585fb165221e443f8b37165a2ef45e78527158612821e5c5850b160f2c22e819d176d0f2e5df8bbb12ea2e540ad8bbd166e05520d3c8610c2e213a03dcb9500f6069a147c54918de136a0d3cbbb166e042c09485db12ea2efc0aac7dd16d22ca2078c9ef0c0603be001841d03dd030e02081b280f72eec2b8828f00f629cc5df407b977a2eec4ba85710b0a01ec47688f1034e2ee4293815b0452128404d80ef00ea08cc03681ef0b9e000c15f8395177e14d45648acb160a083c4f7844b079603c45d9407b977a02e45dd8975172a15c42c2858b140e176450e8a191766149c03d8bbd0a4e01ac11484a1013601d40f7803d017a2ee42b18bbe80f701ec2b18bbe80f72ee418a876f00f6030c248819708b9030e250815501850a3e5de815b054503c62ec803d017903be2c2858b032e1172061c747017b0c5420940b9977625d410a8b950ae2161437186e103d6030c5df832b01e22ee405c806d0fba2da45948b370b9e2ef205cc571177625d437182150dc207ac5df832b0b1616145ca86e50dba1b3c07780f117722ed42f585ed01722cdc3ee8b69165102e65d98bbd02b60fbc22e8505094202e404081ef0606013c04080b903de035c5d9803d05e61bcc03b80bd051d0a8e1568228851f020c2e240f189c2158c5de82ad02b608a2077c9750fa62cf45b48b2881872e542f585ed0ae216142c5850f0a1a13f406180ef0dc6085437081eb177625d42ed88a7177e158c3bd40ef977e) (ReplayFast.packedGroup 6 0x274c2254729971e0552393ca3f078503b65d9811b01d91c763b984e28e371cd439d83c08e2f3a2414b8e86844f089c6fd8e028df33cec79c89791775098e7ee82631fbd0a0e36482828def2ef43b588b10deb134464b840e8c532ef45a688231042180c314820e8de31cb4399820e848b307412246bb8d461aea377c527059a0d6a36ccbbd0a92320c26e434d869a2f0a36ac6d50db207aa277c1e503c22f32034c6810989017e02f806909de0332372cf511fca1b7e7b08fd51ee6171414546d79bce123c70b8e190d2637e4173408381fa020a368cb6f00111ae61dd86ad9ede3dc42548f590b95112e457844a899f25d4267466d9302290c502461b9cba0a1472f44cf966e133a2c0cbc30b620eba2bec5810afa397472f8e55184a39220c0c523030214aa30ccb9510a1133e5e184cb18fe133a2dac9130c6618dc38a8bb286a32ee4303832f06520d943b8881915322a541a845b3976a186c30c456f8ade16d2176c2ed0b690b6617685b285770aec16c42b5856a386a113c2271c3916d639485b485c31ca47e242df85be19b41708f0c8d570b7c784460b85be3c1a175cf8305d50f8e3058bb8805b00b41f1455f8286157a0fcc96d0d0607e20d5c1ab178119fe14986f08cfb1aac5e1467b8e362f0a2eec7d10d06177233bcbc3166e299458f4037863200da17fc2ff177914f6029853c8cd7256421e89630cc5098e27c82628ccf1f2c33d8697098913864b984e0886f2e5421b8b070869123e23e848e8c6b28743628a0a85eb1f2c17a4601967a13322fdcb6b099917e60628bcc8bc70b140f445db966e2f0a2e9cbc1060e173e29384e88b8b3e04175455f8abe2ef229dc53b044916164b78bc28abf180c3b485488aab1d8c271447196961362237c46f08e207a217ac68303ed045e50e82f481a7034c3688bb2822b2ed408a8be9022d15062b785b28a7b03440c886bc8a3f0fd45df4513873a0e845e6450585aa0b741e986931bf1016e02d8bb689eb287450544ef805e012412540ed9766025407644af91e223cc23044a79ede0eee3958f7f07751246434840087cb38341f28e0e824f049c3938bb480d3018c034824a80bf017c032824a891b2ecc1928c57085511863ed87d903d502a6010801f003209dc05444138042007c6c58d89026e049c5d987071769103643e82cf0e39102e1f082a914322eea200c85118fa213a1d0cf2507423c9a1cecf27073a3c921f4cf2518723c9a1f0c97917750f6e3a783d991de0f821e6c26d176d0f2e429824310fa2edc5da805902210ebe5e184c9187e15521c7cbb5148e12c20ddc1bb17ce06e21c6c1230e722eca1c2c6c90cfe1f2c0fb437f977625e418f40a1814207ba030c24700c2093219fce4909563944733432d9766357c39b43238e52199a18dc4610ddd0ab601d81e3037909ee59e86b884eb09ec13a8bcc81530c0c054427784d61032073cbb300820a4c073425192fe260c0f541f793061a8426241f39cba397c2538837179d0766736848d1c9239420d3c9750de905c6318811881af0f44342820e817725d4041ca1d140d01d60ab81bc805300a401580e680e7035c505405183e607dc5e6404f816213b201ec0cf01a207a2001c171177a056c2c4858b0af216142b885ed0bd6000c03a807302e22e540ec8051034e02ec36e8bb50dc2085437181eb177a149c11484a105a613e427784f5177607bc1818bbf007a0cac13b8bb904a20bcc02780bd167a01dc219808307dd098e27b8bbf03de2b243bb40518fba07645de852700a2056c5de40518452128416984f9177607bc5df8ac3158e2edc0ce85e30c4621e443f830f04c60aa4503832100a10a8e04c84af03dd0a6e7b98fe51f023f54175828b8e523f0a0b8c075172a05c45df8c9702aa25d45dd425182aa2efa10ec86110ce07760cb80c283b325d45dd41d790ca2b6c26c40bb8dc2085437181eb11da1b745da85890af215c400181a70dae075c5368bbd02b601cc10e80ba83af152c1514171966e2eea039c07500062e542b885850af2162c2c487dd00e501ee344820e80e701ec5de815b00f62ecc0cb807317661b3c0cb845d10a62edc121816702e106ae2a785ce80e711745de886310de21a412680730a5212843a084f703dd05c65de822905a62eec0f78975143a06aa03dcbb300f628745dd407b976609445d9815705361b3c0cb845d046601ec10a886310be21bc4368869048e02740b881dd177e26041a58abb157a075c1f382cf03b20ab45da41d7976610ac31a8531036505c6367819708ba08cc10a884d176e053c2fd88191652075c1a5828b02e22822128c25112ea2eea156c28f067d0a6e59b8bba85170ea40a78811177e02dc55b83130805077636782a91772281c19083850752065c12181dd177e0eac51d8bb5176e06ac3a642518d9e0aa45dc8a0706420e141d4819710a62edc12181ab07c601641ee8bb483571b3c1c280d7940e0aa41d480d680f7055c0d54075972a15c42c5807b00ea055c0d5cbb316322c5c584821505161b3c114864517761ae450e8251140e104412381ab0d020a5c0f58171109d0a2e5328bbe846b1b8c37081ea843b2c645898b17172a16142c58215177e29cc10e81eb0dc61bdc5dd421d976e067422e8233029e1b8411a84bd0c462ed41d48243043a281c1548321177201443a6410f821e)))) (q (q (ReplayFast.packedGroup 6 0xb3e34c82ce875b12cc1d64891890e1dec2e3488f9e0a3c62331c9ef0cc522367ae888b9e5a206c7a64889850a001406b48879eb239543478e7f0eea182c7288e670b2a3c7473d8f310576204c781859b110b3c6417848839c7e1f8a2d7c29b0b5d21ee002846290cb0a2c80c886490eb0aec71f8e7b0fc7392419f8e510fc521ce7a68fbf1eba129a276ce7b0575022e04584ec90e335745d98bb51ae61c1c2b4486f9ec216ac2ea85410b8a219e2db828b10cb3f547f284550dd904c60988bcc8c832ecc431864090bf17242d384348e670a54399446f977a16c40b1853908de126a244c48904f121665de85390fd919962db828b0cca16ba27bc4f709f207ba428cbc308de16022bacfdd0aea3f7a356cf4f1eba1ab47a34291852206d2426c7730aa921260558114908b014c068803690871b540f588418ca2046209cc65102fd04ce09981388c8f0f7c3234547977e1dc45658546907f02d40874299853210fc399474b977a16c43a5469f8d3e17723f6c7ed177920f624385c69077043c5da48279cba209c72f483982b61172066c0ab024a105c06646539e4a194c793482f889620ba220c8b1088120ae3ed882a906f153c5db44c398e6130a41ac045017d20ce5238a0c905f130c217417b82f60c92147c28f176920b650e852a90571a840344347868e155a401c68d100520a621181ef083b3da420e8f6a89b7080c3fa4009949a0022261c14502922092217c6b5085d03be7b48f6b084603bc1f9444b8286051c412438b8d020e2a17bcbbd115e136a03dc44b00f506b60d682f680fb0a5c434807c859f05240a382cf0986316c35a42859cba0a1472f4825977e180c2a283c9118620763b8820e8feb055c22e47c18ee20f2210bc217041d19560b186548a2b194428a46b38d66083a3dfc0330fe91e562e185c68e2f3da420c8f6a8df32b0c5638bce8d9b1b34319852a8bf31a741c942f797720bdc62d851a86d72564107435f92da28fc5064031807200c41b5835e8b530374316456b8ad60eb205fc35b06be02fc2fc45a38b4616a45e6465588622cdc24d46418d1a195432081b286471be43e083228dcf1f0437345058f7e1e5428242738df21f0413945bd8f8216f2178c6f90f820bc22d7c7c10b5d171e37c85c684b31efc3ca871704b111e63ca87bf08f1166e37c859a877b1be41de419b8f2a066a2e1c7950f7e170a2b4c7950f7e15a223bc7950f7e11da16bc7950df21efc16b44838f2a120a244c7950f7e1222397c7950f7e1cba16ec7950f7e0b72081c79502050f4e3df83d288bf1efc3ca845e8af71efc2bd400b8f7e002c7188e4687031f041c043ad8f820eb240dc6f91e7d205e3df8e2e902b1efc71648138df23d02406c28d03c206e2320ca2d0c8214aa401ca2d0cb112960b185b109491ace5dc88c30d660f8a3fec68d10c612fc0bd852a8d67316c17b44bf90c612fc3598558879f0f3c26345519786168c2e485508feb011c018466190421982359c0450d660d6a3f7c15908b91fb60b185b109350ade3df86f90f2a0adc2e387c305ad1bb63e0856d0dd91fa61388e4880fb05740dd807d04991f8e7348e350acd105620a81ee8faf1efc3ca84830d260f4a3eac281179915ce2b982ba8143291c396402b80ce00ac05047c5978625d430047c39e1e0fa478847c1977e40ac5ba902c8613395c0ec4289864a3164184428585120a140f747bf9c461f7c71247bd978214c4235479397861e4c2a946e59ede1b923ddc28b1fa91ee647888f303d51ed65de8bc30b620d0c250815b05f1136e5de8abb09b518760cc861c8b83170413c47ad977a2aec03547a7880a2ff420347a58b620932127c163049d1e6623385b107f9093e149824e8a9705942a442d58f2a2ed46ba86c105a90dee5dc844900b20dea128c1eb04a2152a1bdcbb90a9e0c541bd479782b6053a196c795176a35cc38382d485931e54164832c8f2b351c0698d488e6b38fc72887348cf3182c78e43fd977a14a433c40b381660ff23c9cc4908691e463e787d103d51e3e23385808a3b2eec2208c8f0a390b2616481030e0e35d23c3c21303d51e0635189ce8eff14c4272442b88560c942468045052e06ca331c41d13d2198a21ecf25087a3c9a3bec2bb1cce39ea3bdcf250ef319ac793477790521402372c3bb1f7d0b2e1b9836d06bd09ee13d8bba85771c5c15d42738e2e15f472b82731cd6163c73f859705960ef4305859d1e3a150479885b71e821b942d742798e2e09e23bac7170595163638b858c8edf1c5c13942b78e2e0ada2e1c7170b850b5e38b82d68cc7198c0f747598a4e2f023abc2e505891d5617c83428ea725e45dd474d8a52139a02ac40700aa0ff22cccbb3145a18fc29544d797862cf44b784d686473c0c78f831b0b223d042cc8f510b3a3d842a08f730b6e171419185ae86373c7c18d4341978625d41a0474797862e3c4c084d28e8b291c36e8a191411021e10283b70162021a373cf4d1ec616ac2a085b70b7e0e0437383ad0ad611547f28fd5051617147b985d50e8312a47ac468f9cd60764255868e88a7114c5e0473b9c1a1f0c70747379e4a258c793473584e2399a399c5ad044914d65df8535192e151a396ca1911d20fc2131cfdd1fbe2b2c131472b8bb22864316407b80f62eea186c005041d01ee03d830c81530254054444b9776) (q (ReplayFast.packedGroup 6 0xfd45a68de70e62089c005871b108e39cc26182930bfe1cdc03c882904e517763dc82130bba10944228bb48f972af4280402b8a9a18b421f853101a61b745da802b108a0be21bbc2bf06ed1af65e08bb90a9e2eda072c0371782200c2858481057a0c8429880930f96010431685a901ca06d440a838705f21af40e48bb68f970af41908bc10a62287436787fd10c61a344018453169a0afc3e387cb06f2130a3e5cbc11772153c5db4037a0322f044018bbf07ea119c7dc8fcb057a3fb477d82bf0126379c398822700163924255857f176e37ec2a786931c062ee478788a91c863954735858f06ee220c5e082bf1006114c5db854f17720de415e854d0f8e142c2408b4d064214c4049868d10c61b3c50e84c30ffa010431685a9087e039421980c3036a072427780370b4e172410f87ca9107357c1648f7b1e8e1e9c44187750c160c8c73984ec898719843f887690ec6083c33387b886f32efc261872286ef2efc1b98837031a1c6a165c7730f7102ce2eb853105960de41bb80b290df15042ea88b89007024c19087bd176d0dce47888030f710af6437845306e60af2059c0b3007210921b9cb370e522efa15ecbc110de379c3988227001638d4720857d1fda024c44d82bd06e63c3c5db86931bf6380c4548e3d1cae076446087a70aca3d1c80c84671f722efc1fa8fcb1df639cc1c088b30c163dec44b48c182060b246b98d5d010e211421248bf9df6379c39882271c6a390472a868f1166182c005857d0b1e38f47288fb91f963d1c44bcf1d0b220ef419184ed112e399a1b9c54f176d0af644d8bbf11a22f044378453057e2dcc41b844b0ee62edc2a782bd0f72084c3638425108a2eca15ecbb514961a8c43e89cf06160af41b9489b978221de5dc854f176d21be04983210f7a2eda19fc33f09d9217e5d98a2d0c6601b2415c10305cd1ae679887c88a1f173435c450794ca1ca2049cbc10a0e13f404987ec84ff28fc3964093977e2f042f58507057e13f4287850d01be2e544158bb30e562edc2a78bb909c20aa406986dd046a2ed410a87730a7a20dc17c802b11d2226c0208293176a14f40da8079038e072413f883b060602c40f482e50bc500ae31682b9008210cc1498bb5036a01e427781c70392172407a83030056024a41bcbbf16e6234429a482b863e20dc5dc48178fb221ba210ce351c7a159421048158526090406148139ec63dca2f1c53d0bc507d670681f51c1d09e671a84770b821fa413c4803846a0bd2363c6c710551f5672e8e5f08e61f523e5c2f908690b3e1678bb48b1b041c3e542df8b1a0b7a3b7c76f05bd163e2c6858e87031dbc2c742db87020b6a168c38105a1166e409859a8fb3204c7a947c990263d4215ac2b5102d089e11388168eeb3a043ba47999c32205239acb75177d06b60d68bb88e5f217c5e146cd8d9a2eca2afc1470abd133e2678bc2868f21dc1a346db92ee1b6a38dca690f911bf64018bba8dd31e645de4087819e021a356c8eb0dd10f1e3ec8a690ee60f1a279c6ad1775047639a888280ef00ec08e81e3009a01da278c4f109e60c0a378ca190df902be04780ae826f362c6c486f1026d1be637c8fde8d532dcc3b986a8851316c4264419197660f9c30186890511028e14b884e8117028c045418f8322063c0f442798e5e09e227bcf1d1e6111e627984f103dd11c627b8fdc868f28c42384345868a0d1a1fcce670ae50f067ee8fdf158e3f7c1e0871b15860fe215dc479057501b60368bb2917b05a40f548bb8b3a3d842a08f7311731714332cfcb177e2ef47dc83f50cc922de1e98564916b048c07a425584aa205240dce5d04e51b5e36b88148e733cbc40d46d38d8621f445644078956399a1cdc39b03dd0dbe2ad84070da60ea41b7466b9b1604b46c442d785ae171c6c58d8908263c9479387390cd51f2e08687ca909b284c51c8a0e8bbb1a742ee41319b1204be09781308de3001437843fb811e0fea087c10f176920fe41f8bb4835b2efc46181ad0a89043e05a82a5021d1c8e0a5814502921c8a148c1e1052116f61708fd48567016c15944f98dce3d342ea8fdd1fbe3d742e284f915960a2c07786e50b791f263e4884c86d73c94793873706d5048632781208a57057c295417b82f614aa44fc5c9068522165db8dfb0d2611da3d3cde70caf2edc6fd8693113d0fa640d83e90cad105678c88a280ab1e9c02a84148843220c1388e6688333da47b5841908422f320e0cbb91e1e122c44241ad838206b2459ce7f0ee917f602885fd105122b63e3886310a51e960b187a49153385c40a40b3876e02ca452c53909491b6e34186da91473cb440d45618d2e1582450ca19046a0aa2143c2870c050dce327851686db0db41b982b89133399c44c4029805207ba44fc2e707a52276101820503d1226e1d483f08f971b2404146db8f961b6a028cf691ed620a4210841900a1226678c8e7b05763c0a1c5c7db071513de27b8fde90431dc455e87690ef3208428043239e3a16441de8efb1eb23c0c1918f191ed23dac17889ef1e4a3c742c883bd1df63d6478183231e32108c3bc82f0912f186c1e8824a8b5f0834117843484973d641cc80ef1e62167440985411ea216dc7b085ae84930924604824a912b0f4c71f42af86ae0aba449c09704ed221e1e985668cc7397471e888689673da47b584230cc5) (ReplayFast.packedGroup 6 0x2f0c5c787c4857f0afc5e042d59766357c16a476d9f723d647b085ab10dd1ca6798859a8e4f3ee42ce8541177a3c0c18d87c91ec23dcc2e2857510cd1b466ae8bb3176a35cc43887070cf51b3608e84ec8d7b077c125467b8b8212ac13c442d9e0a0c6c78c859b085a205a2efc2790ad2177a216c8a3085a1ce232ac48b1df5190608182c91aea0da46af45df895617020ddc1df0375177645887ec8a57323c29580fc8b530ef40e045119162244a285c46707d513fe14980c289f71b3407e44f7827e0fca26dc6a1139d135e5dc8f110722105216dcbc30f9a135a0d8cbc30fba19ec5de8b69098213342298654807720a4028803b03610b0616d82c089730cac39444b180262ef423385290fd9081e10482070ba50c8e3ea85c083b31a7425841318262362a012ce491aba0b2417383d30ace2ecc2b983550575004e0098bc1176e00940ec854f0a120c8c5dc434d948e21f4303821a86471cb45238bb505d7021c29e842484372ee419483e30c9e0cba0ecc0931782004c0128bb70a9e2ee414981930e5a291c5da80870f7a13fc06340e39ede0baa012cbb300262f045db854f177223a450c80931ef6021419186cf0e4e281c50683a90dfa175c7ac8201171e40641a680251e8e153c7878bb90916379c39882270d263574164848f1152390c71a8e3d1cae0764005857d032639cc45982df0b2e0ef427d84531f7235d45d98fed057e0de46fd87a7084213b41b686ab08ee17fc78e84631e62086c3e48829117500965da80b501c6136c01282fa86472ecc0098bc1176e024c19186fc804b009425c44db82ae053a261c21f04321902191cbbf14322ecc2a78bb911d20214072901904fe3d643498de71aba0b2424788a91c6a38f439882271c86392472a868f1aea3dec005857d1fda122c78782bf1e8e37ec3d387e30ace1dd416f8597077a0db47a3854f1e1e2ee424586931bce3574164848f11521cc41138e431c923954347800b0afa38d471e87a70fc61dd416f8597077a159c5df80e504fe3dec7f687bd09fe2efc1fa8fcb0a9e3c3c5dc8193098640647ac848b040a16047398fb909da1aac19e8f1d0aae0bc40ef8f1904960c8c78244c3860e0cf426d81c30aad12fe35584f70b350db66ae8bb3177e0fd47e586931bce114c23383791f7239cc27686ab1e3a0bc478c8f050b8209e41aac3d108c50c8e1e885c085e71aac78e42e38076155a168c481084a08ae17c804e83332e3452486d081db180c304853281cb2cdc28340e381c614c427440e38332065c17d40c7860e0cf42ef40c183d618243b1840e810b1b14419403188622cdc1d7402b8dc61b8411a8609114e1db2009c01301262f042988299008200ac01880e50a120c5418c8511177217842ab8307018e023c10282f9010e2ed436e8a470d6e1c0c5c780e706b2154c39780850182038c5e640e5802600ac5e080930e560fc40728013178214c41b6887681cb2ee45238bb5010e03942128845176d03963de8bb68113034c36e80ed176900c6009804100562f042988a1d00620c5428883f11772178452380e5060d00c6367801300562f04316870304560b4429882b90082142c1498079090216a401882f3084a081417c808885a32ee45238bb5010e10944228bb68457024c3de8bb681cb021c5da40b38f8e19843f8401397662f0429882bf0d9e287400984530a1202cc3468863097e1ff41158b4d0f8e0de433087f101c908ae5e08bb90a9e2eda059c2e317820b44009822b01663c3c7f6809308a62efc1aa8f472032379c3988227001638d4720857d07ea119c7dc8fcb1aba0b242478efb1ef62edc34988a90f4e39cc71e8421070213b472b81d90eea1aac19142e38026114c5df835505c50dde73988be86ab2cdc39442e3a0322f040098bbf04560b441718f0f1bce39241fa84671aba0b242478fed01263dec5db8693115239cc45f42e38a9e2eda168c22b17662874367802b06bd08ae43b8bc080272ecc50e86cf00562f047f6853101260b442888a07171e004c0368045057a01142988275060d004e5d986cf143a281c5c79019062a2ee41f88a3f1eb23c3c7bd85110632379c6ae82c9091e3bec3988227001638d4720857d177e3f2c1fa82e30026080c26d8851075e3ee42d385ad1e8e2edc0ab8de70e62089c720853100161a4c0b3854d101a070c45485fd0a2606ec71e8e730456206a171cbbf07ea3f2c80c83151e1e2ee47bd831706323bec18382f9040a17dc2c08e491e8e3ee472a8bb70d2622a47398e3d0d1e0e0472888b30c16225a168c0930f7a2eda15ec203057909d610283af048209d215ec157075e09d611d81b281cb106c3b48354818b0844212402b900600ac5df8453057a2d34394403785a20b8a015c0e51abe0b243d38de7091e2edc34988a91c7e1cc41138e4306422f045d9862d087e10cc29882b9018a00dc2a6827501263bec7f682bd100640643958f7b0d7a0db41bb8f591e1e3d1c2338fb91f962efc285848108a60afc1bc802b1df6379c3988227001603946af82c9091e2edc34988a91c8615f43d38e3f1cae07642c78bc1176614c40498fed057a200c80c8f7b0d7a0db41bb8f0f1e8e01045df83f508ce3ee47e5850b0d061ee43b187731ce622cc3058f1d0b220ef414985570fd601e40f387cb049500ae01582a90bba23cc47887910082))) (q (q (ReplayFast.packedGroup 6 0xda46ba8bb50d9e357473986931bce123c4548e490e62089c7218e550d1e22cc77d860b001615f416f8f0f1e3a16444b68f5912ea40647e5854301be058c252880d0672141408e84ed1e060c6c78c859b057216c40498979004a037c5db806d008a20d42f485c904320d0a15ccdfb057109d67dc82e51c6a379c24788a90e62089c7218e550d1e002c2be88b305be3c3c78e8591177237ec3d3811d0ace13b413a842c85cb2ecc3678c8f0f8e2d34431868d0ffa213c295818d03421d8c16bc72301650ae671a8f0f177209e424387390fb23d842d585d50b8a0bb42db85bf058215ac22a8fe51faa0b841dd84f30b8e0b5c239851280a300940498e73176e1a4c6f3848f1152392439882271c86395434788b31df6182c005857d05be3c3c78e859112da3d644ba90191f96143427e8c1901be18b415c8f47077a1c541498345085201443d386cd0e4d07ce5db86931bce00940d88b9517722f040498c8f0c82123c4548e490e62089c7218e550d1e002c2be8e7311660b7c4b68f5912ea40647bd8fcb177e17ac27e8c4d0a8630647f68f0f12f2037c3a2848b176a35d42cb82e5176635743678365004a06c45e08bb90126323c5ca82bf05ca2ecc3678a09148a28e46ae8f0f176e1a4c6f38641091e22a47248731044e390c72a868f001615f473988b305be122c2cb87451aea2ed44b68f5912ea40647bd8fcb177e17ac27e8c4d0a8630647f6897901be1fb42d884a507ea22c455f8dfb0f4e047427686ab1e3a3cc42cd81f317661b3c4ba8bbf098604e41a180fd16ea14ca0f9ce350ace09d47828f1911461f647b085ab0baa171417685b70b7e0b042b584551fca3f5417083bb09e6171c2ff8f0f17720ce42e183d10d0a0a14194800501ae18ec4898ad715b607ca1b2cbbd1f720fd46fd87a7023a13b4355842d04ea159c2b48e350262130c1a8c5a7113d0ce62098479026109d62e082750cf50b965db802503622e545dc8bc10126323c3a28bb50a1a13f46268979010e0a4c2148bb50a7a306427f804102ae155c0f485e3038e072417283030bca03d405580d302220ea450442eb8a8a31cc1ca41b1812625d45e14093804a024c5e08bc309fa2efc5c781b0804b00945e042bd8c8e0aca13ac473026106667a3824a830b050c3b480b282732ecc365885e804b14c401240d9976a21f42174025976e009433e84b112ea40644b68f7b177e174c5de83f50a9e3c3c5dc86931c92379c7f681391aba0b2424788a90332174c5de82bf176e153c5dc8e490cfa12c47dc8bbf07ea3dec0128139030a114c1bc850917661b3c647897512f2153460c8b4d10c61a3403687fd016601140b2835b101a06cc06c80bf04321cba0ccce73117d061677d8de70e62089c00586931aba0b2424788a91c8615f472a868f0b1e2ecc3678fed183225b44ba9019191e153c7878bb91f9613a40c2806d008a0af413a8306830b38d471e8e511ce622cc30588971e8d04e67f680251df619f4258896d12ea40647bd8bb7177e174c5de83f51f7225e42a78f0f1772153460c86931c92379c398829909fe01042ab81e11bf6380c45481390a1202fc397821f06ed04e66f38731044e002c3498c190082155c6fd8e031152390c2be8e550d1e163c0f084ff02ae0a647f690190a9e3c3c7e5854d046e13a42e483070a26081413a84c91c6a39cc1178662804b2edc2a7867d096225b47ac89752032323c4bb89731ef62efc2e98979057e39247f680251fda153c5dc88e9177a3d647bd8bbf07ea3ee43498e491bce1cc411382bf0672114c28482eb176a35cc43e86dd0332291c3a28103170e123c4548e431caa1a3c1a88e3502722dd46f38731044e002c349848f1152390c2be854f1772122c80c8f0f1f96306427f87a7023a1dd416f85970ace16bc72e85730d563c74798859b03823c1473985c082732ed443e8bb9177e112c0c2821b0272118219ccfed1eb23dec5df8bbd07ea3ee460c8e4909d20a4c2a78bb9091640647878fcb18321a4c6f38731044e002c27f8041018e081413a8087099238d47398d731e8e37ec1178e410206380c72e8e550afa1e9c4548e6b023a159c45984ed0b820b7c3558f050b2e3c742d440259766357436782c91bf61e9c19c8025177a22c45a6885f00da24440604025977a2ee42458f0f0d26379c6ae82c9091e22a47248731044e390c72a868f001615f408e877505be165c4748bbf07ea3ee47e58e350ace00945238e7309da1aac78e8f310b36070478283650b81009671a845306f21a4c6f38d5d0592123c4548e490e62089c7218e550d1e002c2be877505be165c6ba836d004a12fa19cc6931bce3574164848f11521cc41138e431caa1a3c7f68c1909d2379c398822700161a4c24788a91c8615f42a78bb9091640647dc8f0f0a9a306419e83390aae1ccc0ef80510f4e04743ba82df0b2e3d1c1de859d0a8219942e28f731ec21f247988f1d0d5639cc27643519772291c4748bbd11622d341a8436587a21a1410d418597722efc0c2821b0ee2112c40c860906ca14522e9c67d08ce16c42588979176e30644ba84c90be608142e94533977e29a43b9853289f72ecc51684fa86a32ef43e38bb910fa0664303821b0cea157c56d86090ca20d421a6cbb911d21f1c1a6467d97822f0c4ba8bc3177e2da43ee867d177a14a45c781b08f97) (ReplayFast.packedGroup 6 0x15c42c5829700c212b40f7811b03262eda08dc02710d22ecc1568bb6822b2eec0728bbe805b214c121802c809f0b8c0f7402f97760a345dd8975172a140c5dc804f176a1adc4798bbf167a00bc10984b8805f2e54378802f0c8a02c45d9804f176a01041ee829710c21882027cbbb12ea2e542818bb90de20aa4017864501622edc5d985d90362013c5ff803d00060254073404f8b1606c40178bbf177625d45ca850317721bc415485310c8a02c45d980410326211437b8bbd009e17643e98c4d010e07a400187ef02b203a408d821d07ba0a7c08a8243075203d40e782c28def03945dd46f197762cf44ba8bbf0dc61b8425c46ed8dc61b842b1c32b03d60d2c2b145898bfe07ba2bcc975063d140e5db8c4d04f7153c18a826c81632eec4ba827a805f00bc5dc8315005e2ee45db854f189a09b2027c0ab01621bb2017cb95177625d418f8bb3005e1cac15486e10dc62cf425c8bbe805f2e545dd897506421adc5da831f176606c42c485790de2013c069803d17fe03541538003075200bc073404f972a2eec4ba83210d6e2ed4281831f176616242b8858b189a2efc0728bbd09360564183808f009d1bc65ca8bbb12ea2cf42ec82a90dc61b8425c8bbe8ddb000c0f446eb8a9e0d4a366cb390d9906c60d88bba8d9b26043a146cb90b621e4429433590fe0cd2347c87d0dd506c60d882cd051b2ef40728bbe849b0a3412645c38a9e0d4a0d8c571036203945df4427852609dc02f815d07dd06c65de8163084d019e04381b080c725d42e18bc2805f018c01784028087019c02184028d0311f45db8dfb1c06047233ece3d1cae1a3a33acbb30d1a287419244c389862eda203c2c908fa380c4548e3f08be101c15d46659fca18b622a862c89972f0c5c7897509950a1e5da8603050e193c12b45259782064c2a1852509c9198e5da811b1091192e37c8fdc83833d640e04647811e171a320cbb51aea1b042414631971e2282316c56d0dda15ac5ca80368c1f2eec4bb860e8c030a5c0b181b28bf72f0c5b38746806b0a4c01a45738552283c210c8f104690f4e6af8bb3176a35d4360827885770b2423e8e0311520b9c1e984211c6a11dc15d87e90ae516ae30d8136897f0c5425f447988f22ef2261c315097f16ac26184bf08a613045df44bf897e153c1a945e391d21bc22ccc6810b31174e065805e8b8f058c3a845c392f225d418e45af82b60fba2d5c4bf08ce064c0d5408b811607a213fc96d04fd16a6195871c8117227401e808a8b2729d427144cf878e2efa25fcbbd099e2f0c25f8a65177d15165de88af0f5914ce1008e4881cb25d4072452d877a1672295c681091914564b6831e89fb1f7c42744f384ee05aa26ec9750601133e2a784cf189a09b2267c54f06350a662f58298881f2ef43b08a69081d132643e84c880132db400444c98fb6188a222cbbd0ece2af422244c3862a2e542a7831a851322741444479969a11e21c4c89d10710bde5de860309ba0bdc1c444bf97862e3c267434197861f4c5c7834088f32ef456f86f688e72f0c3e98b3d0125112e12b817f050d017e13b805f03dd04ee5e187dd0bf504d609a813b03dd10b65e187d30c0110361dd888d1edd0d3e181834e87a3291c3dc80d485eb1b8417a435383261d320cfc7b90541037e0cf80de869f0d3c1a986f282d705ac133411d8d2622a202ccbb500b20a9408e43a19fda1152191c3a106450dde1e381ea86db1a8c18588c516e6273a1b4c7b90c2e07ac318884286cb1f7c42b405f812a017a1a2c64b03d50ce62e88bcc863b08042eb8342850f2adc55c82868637064c3bf42c58406081418e42b990c21e44427425d8a62097214cc52d05310a3e10085b10f2e0a3a11cc87d04710a3e2eb875485032ef40b083ef01021282065c26b019506c642281e8823b2ed4224883e81bf06740f440cb82c20fba049c4cd1936132a028c8630d9e213a012cbb7004a153c5e04025812625b47ac897520322f0c0d889fd140625dc4bc82bf004a2e547bd8de70e62089c00580511c6a39042be8e491caa0c8406f8bb70d262ee478788e90f7212bc5e08fed1df630642a18c4d09fa17ac5df8e7310b229a43b98381023a2efc3b98bc310b229a410a82bf0b62058c452880d157e14cc1ca8b7506ae0d0c162820503d200e42f480bf0c3e032c43e828e823b3ee46fd8e03115238f43478e511166035c305811d09da3c0c18d8fcb177e0fd42cd881706f23c0c78c88a305723c9c39b8567122e24543d3839502060b2455e86031aea357c34c840c823b047473387a71cba397c23982c9050202fc0208d5c81af3c3c5dc85970b263c9479387371e3a256430580d705cb399c3ba405197823dec0128339172a06c41908093057e2edc2a78c4d09fa17ac5dc8fed03e623a402882e510b10ce60498975178506c65db81b10a9e2f02096cd8b1b1204b419c42b98b3610b440b85c111460e743ea42758482087c1a141f382060b246ba86d31abd06c65dc802503622e5404980df057e2edc3498e491bce1cc41138bc11fda150c62684fd0a1a17ac5df8fcb1ef639cc4ba896d191e40647ac8641091e22a47218e550d1e22cc0f98efb0c1601445d98d5d06d22ed46ba87ed07ea09d45db8bc1177e00940d88c4d09fa024c5ca850d03e63fb42f58f7b1772323c32080510fda0fd460c85ff1766)) (q (ReplayFast.packedGroup 6 0x11121c6cd8b1b12104c1c6877a885b2f0c4b7842c885714a429942478a52058c123809d08551e5e16981ee80132bbc4408b8d001107ee0fd841e8ccb0a2c332477f8b620c72208cbbb082212c21f7c15d07dd1d46301860906e1104632284108a9721a412a43b3876602120d9c67d116503c65de8079036603c42a546d797661b3c3bf45958ea22efa2c9cb95141510d621a8c4d068516465e08753189a09ea299c4670b2508362c885950f863c7200bc0171ae6040c36b87a70f2d01be73585331ca9005e00b8d7502061b5c3d38796802f005c6af82c90dae1e9c3cb4017976e005c0c98bc0802f09543cb87a7059235745db806f040a005c1838bc080df14f444e8015002e01bc361887d17821f9473984ed0402392471a8e3d1ca2399c72e820d09fd1fae5dc8a4711921ee429747e597820c1c3f242e785920b9a0c2c8630d1a2d340c240e181c203d23f4c7df172a214a3f2cbc10a6213a45ca88ac8fc70c5c18c889c802f003c00b889c8fab2f0429884e6896f216c25b406f80de1f5412a87970f4e040c6b982c91aba2edc29e800d060e2f022fccbbb01fa1bf21a6c5f906991f5644e847f1781179e71a82011c7a39cc7248e5109da2224733421f843e08642f346d59c0622a20eccbb50daa07640f547cd81fa1cb23d6ce7311651e5e1008e7310e912167ee83f5090a2ef2295cbb3143a1b24295478982060b246ba86c51abd108643f867084a31b84371842104a103a6075809901d10dbe2ad836f17691dfe4168bb28deb1bd45de4779943a0d7a3b4ce551cd51d963358888882b2ee4787848b08291d865c780ba8ebb2ef430780c0842f1cec10b4759943a1bee34686fa8eaf2e1c26c475592ee0e2a3a9c75317810aee6fd8bb71bce0aea3a9c54f062a0c6a31ac7530c691ad635a87518c060baa31ac6351775112e2258bb48e9b154c5dd89790e5910be55d8abd085d1b1e32786c68cdb2e3c336403f807e078c0da474782f2146a3a2c2fb0e8705bc30945fb97861f942fd47379412324c503470f94461c3a399c4530bf62efa134c2690aa90aee34982ba80e301c40de45cf857e13aa268c5270a9e14821b3c8e906cd095e2e78bc082ff2b7c268417d82fe095c0be820e8e5f26244c5861706a91c8e18a872317711c9e0f987a68e470c8435b471f8a62077c2ab46659faa16e4332471d9bf60ad43408e43061238fc38287a68cef25d433b41d38a5e074c28c4711972a1b74311470f87b2282237cc0d31409056e0ad8017113a16c403046f7976a292c11c46f181fa2282359cbb50dba291c0bf469b886216c45dd89750125185608383d90c2918ae3b287788947128c5dc46118d36275c4e742619772181c31582610d650fbe10083ee896b2ed43518a4310fa1b7426342178d4a085c0f842eb85d62efa074c0e9096a1842278c4f100b909460f588c704a11bae0c984fe8d8f2544197469f864223a4343c53100820262317c62f0c9a046223acb8f0dc6042408384748c2b1e1430a463b945a18fc56f85108c030c1c14643718e6a0dc41e44043976a175c05a82a5012e044402181ee8bbb177415545e38e6a14d22eec3330049170e3678b8d148a047a2d4c8ab122513665168b4715b621b426c45938c8a177219cc5c90671162e3618689145a1c7c31f88690df50ad615a8e0d044e1cc46f38c1b1c1d16265db81950f110ac602282b080fb218c03e428f851e2f0a060c0c1177900ae4b6802a818f30d406342dd821216a20b5c2dd02d515e62e18bc085130a245e14185829606120d3cb8f034d06c63f281b08ae31bac5e0452390d218021a9c3531781140e4b685e2863b0c745e1435186a22f0a11cc23917690c6e18d8bc084bb0c5412e40898d9e02221dfc3bf178509ee13d8bc0815f07fc05744d592e21b1a267c9710d3d132e00e801903e1130e02085e08373224c13340278942009c0dc44598e6a116225ecbb310d205ea24acb43168e2f3a049c0931785101e190875908d5100e19087bc8573185c15c42c7858e1d5a1eec18d117901f6434807d0b1101fe3e98b3909a9009e013807e87971b7452380d4864b218c29183250c761a1c3014269846609a21ddc4bf09c22ee21aacb8f0fa6026c15c413b97862e3c4c0813b19321c42171cb3709950a5e5e0819d09020aaa146cbc10a4e119c2354281971e15e2135c3a91411092623384cf177908762ef83550b8106c63c1859282d7101c2764159875228fc201411b82ca04565de82cd045102067b883ba80e71ee435b4065897e28643ae404b8dba12f43878622809309ac0b5402f8bb20aa2016c57909862ee2001cbbb023600bc08a86e9189a2ef429487ed013e15c42c58b9512ea012401781150dd231345de85290fda027c0d885710b162e5400189750d9e15e450e8bb9092a170c5db400397660a0404a81ef011e18746268115177a14a43f6809d12ea046c32281b1172a006400180650032313408a8bbd0a521fb404e8975023619145ca8319005a058c2948293055a2eda016cbb30d9e15e450e8a0b177210441d4804b161a00b2032c1e9011e2ecc3678a1d08222c3403940498492171c0408bb30d9e15e450e8a0b17720ea4024806503262eda032cbb3143a25d436787dd00e501260f7806500921f741e5407390a6090c039411b805e04543748c4d177a14a43f6809f02c6) (ReplayFast.packedGroup 6 0xdea401c803177d0af615e82b088cb0acc232878c90071fe433088c30a69155653485548707064c1c145e1976617842f881e8845f08bc13347f58666004c155477f9782000c2338407140915ee3bf8bc2806b07a430e803483ab15ec5e1410b8212042c0ea415594ca0552014cbb3008214c4343802906b901c60ae80708247048c3ac45d38b62174a3f5c3910d710a6e14d862c8fcb09c43be46659ec2167c7b985410b8a1992387ce350e1d071616c866481a312a47ac8f5c808f2ed40688046812f0ea45238a3f038a025a0fdc3a9021d07d67068e0f03ea07ec0f847d986420ea450247d78e8e38d433e46fb90c61bea202c29302c614a4156c193055905fe0bf8bbc87ff0ffc61f8404829f2e54502400f801e17d40a747c985621624236878c8f6f2ee408581290256158c1a58113171e12e415489a517751e6629487ec8f1f2ed452186dd0d7721f435d478994ca2efa3c3ce7311651dde0c985310bfd0dae1b5839117711dd639487510a1503a65d98293008214e40744217842e221a3b7c6b90ace1d463e18f188cdb1b74336474397860804103441b977603f420d472f87c2106a076c0ed177d0b2616487991bf60b9a38ec5c103e2221a387c8b70efa123c35ac2710c291aae34988a88d031a4c4434155966e25d40aa41d58e4a21a40ea467785ce221a32ec0fd063d062630b84908307060c0c4851c8caf2e5406a4647947e260c50240698d9201a230ace49110d182e1908315177228fc30344a1957a1edc3bb449d894230ac24e457b913a081a016c975178616c40314001976e00b40008b950ea5040e08187991bf620aa26bc4d7112906ce2bd81b28c031ad45df426994d209a22cdc10d0ea1066e3fe819a8acf3ccc3e445659e661f62285cf330b35141679887d8841b1aac10644ed8d563c7a26ec60b041913467348774891f39a427642b5856a390223ec2b51c85002e15a800a844f089c720446f844e390a21ac22700150f6e2828564879f14142b343c38a0a38fa164c2c9091d0e4e164847c8207040c2474325864a2eca1a6c31509a10b8e3008bc082cf059c5dd4153833a054a124c1970fc9086e2858bc084130b8c5e1407f80fe2f0a0ebcb4903ad081e3c78bc283e7042430a41b98cee2f0a0adc3cf1769022e5e185d704120edc21a406f886a2f0a008c01108dd015e0fe8742809b003c0ad402d805a37ec15a402d977e01340008bc1011639cc5ca802d17861d7c77d86471c861dbc25588b300de015c5e1846708f22eea02bcbbb0b0211e2026c08b1bce1cc41138e730c8e1dbc45987f50cae00046368bb90ebe3bec081804d177235d46b9808b1bce1cc41138e431ce6191c3b788b30e8e00045e0875f1df62e5401683e1015e015c4228bb6811709545db800117821d7c77d802d037221140c98bbf011635d4081868081172f0c5ca8c6d17822ee4340804d03e6022c5dd847908ce081c26e408b97721ab443081b91782022c1248787084907ce4b98bba837335cc081868081171f1c43e885710fa1f1c29d8bb9148e2f044748bb704aa064c3c182ab057e086c1a683930c2e1c2c3f540579786109452386471c861dbc25588b300de1d1c2eb874c809b040c1648d751abe288c1e140018002357c02687c710fa1c9c36e8622809b39cc164847d044e1a04323876f11661f5c3fa404b976a35d4360845e80932d3454740018d9e39cc431804b0da635d4081847d044e191c721876f0f8e100445688b30e8e1c9c4048783176a000432e8977177500063af8efb005a2f0c02583db0e1e324c1f086d3075239cc6ba810308fa089c3238e430ede22cc3a384ab0f8e22b405a85d700de090c41d8097176e1c9c02b804d009202e40dc81ef000205bc045404b8da635d40818680805b1d7c77d87d3171e1c9c016868102061e246ba8d730e5e012a016cb8f1ce62f046fd82b50c8e1dbc45987f503e61c745c7802d17751c766af87d70dba1c723ebcdfb176e2ed46ba86c10fad1c9e6fd82b504aa191c739876f11661c9c3fa41b38afa06cc3b7475f8ebe39cc1c0475f8ebe379c398822704aa191a3afc75f1bf60ad23afc00b0ebe39042be8e7307011ff6081847c8feb390c71f83088ebf38d43af8e7310c20e0432387c70d02040c1648d751abe21f436188570f0a1e0c71a8bbb010b1b6c50e80fd0f7202123afcbb917821fd45dd47479c9212ac3b442dd8f8e04343c1875f05b91bb611386478016390c2be4477976a35d4360819a836b13bc0da431388ee19ea187cf0f1e320fa2006c015001a227432341b1861e0c4c1f8411b8ba213ba089c1130dba2ed2089cbc117761b3c5d98bb70006021c4ba884501ca1b8437184b9084a2ef4218825d0a4e1c545dc8113042a1dcc0d8811b03d1044e11a86ed000219143a581e8804f009c04f849a808f2ed40f78303008e044a2d0c2010b410c064ba830088830c845064167969a11020a9c15302ce120422e473990aa31b442b46078e8e14ba29dc7c710fa181a26bc693176d0fa626b83e91145121e45187390f86121a21fc43f053a14ea3fac4bf176d132e265873b111111be5de801508dd1fbe5de8205113a11be166846e8f032dcc3c043c3948e0f0a3f2c4810fe91f2e18c8307084a1fd2248c6cf092101b65d986cf00d91e9e5e1834119361f2a306cbbd0ec61832299cbbd15be))))) (q (q (q (ReplayFast.packedGroup 6 0x2e54005821b1772247c06d4123977a196208bcbb9176a112409384a281b72f040c98bc3017a119c06d863b0fe9036e5e1846701b9029605c8b8f17862e5400586cf17762874121805b01b6002c05c8b8f17862e545e0819304362efc05e8bbb0486016c08b8bb50c6604e405280f5019e2f045e184670be60b8a08bcbb917822e3c5e1846710961f3438d80dc81b72ef40638a0d109603f408b40c7976a2f040c982110c6604e429880a501ea2efc06d80cf08f2109406384e8822f1c6c5df40918a522f0c23381d501221fb206ec33310b102e65dd8a1d0d9e02e41f08a0681732eec36780b90e1a035205ccbbb01ba02e45e040dd8f4e2efa05ecbc108ce1aba05cc53110c62eec3468045143a1b3c00585911772045c00586cf177616445dc8531143a09ac0ca82a30d1a090c431805b08ce163418f8a090ec225cc24f80b906660c5c18c80bd0a1a014419b81690bca1bc4002818b01662d3442c40bd89d617dc0c4802481732eec2c88bb9063e25cc233800b0d9e140c0ca805b06a602e405e81e303be179402180dc822f2ef440b863b1776061443f887910c62d3434681950aae2efc00584d9143a1b3c13582a300b61634504849f125e28e449b85e50756001417580b3041e1824116818081bb0b4c012400b90fa002c1f086cf17762874151868d10c6016c5da80dd06422f040d483b702462efc5ca840306360a342298425177a21145a681170e5d048e5da83e10d9e090c431837f17720dec27a838308920ba409141a98f4e2efa06ecbc1176a002c1f086cf17762874151868d10c606a45ca8b8f17860ed41db8bbf01ba2f0c146831903a903765de8b4d0e5e037417c8307108a0c6c40d811683530f8450e86cf140d05b61f08a0c822f19d436b8411030e045c17b40dd837e0a5c059876b0821002e43e800a81772054037400b80161b3c5dd8a1d05461a34121886300b62ed406e86750dae0534159865b04b60ac43ce80bb06422f0425f882d177224b4478805106aa2e545c68b871786100c1468bbf08a60bac1f38bbc81772f045dd86cf0176218c5dd868d00b6090c00580dd0dae05343678a1d05460acc32d825b05621eac08b8bbf02da016c1218bbb0d9e287415188630016037434686d7029a0acc32d825b05621e740288b95171e0a3418b831903a902ee5e18b8f017505b65de8629169a1fc2005c00b1781048e24f85e4822f05343d982bc814b28743678863024601b2005c87d05fa2e540c98b8f17862efc5c38b8d0a62218c5dd868d008a1b3c50e82a30486016c5da800b064205b4201809906b60a34159845308fe1204322865b022e096c2ab82b103be01b41818338801702945ca8193171e2f0c7e58bbf1df637ec00586931aea1ff470188a908fa15f473983810ea63c3c5dc90191fda212c5c38b8d10c62eec3468045143a1b3c121805b1ef61de419d81db03c6077c13481e103ca2f0c2988193008a090c02d84670aa213ac2a681a9024a179416982ae8353168c5e68225087e06a436b817b107d09a65de8fb907ea0d8418c83170d9e1de47bd8bc3176a2874431805b075228341d28509090209a407e814d00da1d6401e88b4874b0fd477d8381203217dc3a3818511660e6426e86790e52092c7a3436180861d1c0c288b30732137433c872904963d1a19dc75317721de47ac8f7b03263f2c5df8efb00161a4c6ba87fd1c0622a423e8f0f1fda14c41ad87bd051a19142298485177a3ee45a6855f022e379c2ab882b03c6077c44a88290732209c1398f46867300f407a42fd90fa0292151c17505450abe1cb836083b70c6418b8b950ea62ee40c98b8f177e090c02d833703b60cec2848233055e24bc17e8b95171e0a2217ecbbd0bc608da157c24300b6064c0ed8233172a2efc3a98bb906762eec367884b0a62218c3468045143a28344b98977055e2e545c78288855f2ef45a685550aae07ac3b5864d10061fc2151c1730df5045e5de8b4d0ed601ac37a83e70f661bea052cbbb094a02941908bb50a62218c5dd868d008a1b3c121805b054614c44318bbb0d1a0114052832106b60d7404c8bb5105a05b40c98a1d0d9e0ea4221844d0892045c5058bb912ee03f44968917177e02f40f181df03ca07841d283a705fa111c14682af0bd60ce2223cbbd169a18243b184470fe10a8e2ad81df024e0a8a2adc1931776090c02d8383177202f418f44a58f4e2efa093c0ab1076049c08842af851a1bbc2f582af0e32156a05ec9770a62218c34680450d9e20ca052cbbb177e1e9c7e58a1d0d9e09ac6fd800b0d2635d43fe8e03115211f42be853110c61a340228efb00b63dec3b080d50e6e40647ac884303c6077c02188290e8e163c24f85e5087a02f478785970c5a14c423382d306c20294252462d977a3ee41fa88350cf21ca42ce85410b6e3d1c35c8f611ee617141458fd51fca3fb431648438d9e2eec0c98a1d140e163429888630d1a0114419483f829a0af241ace731165127e5da8243015620ec24f8127824e19d2419c9730172155a022c041008a1b5a2b8cbc108ce15c20c0c633030120b61ab892706f503860b982bc81bb0374070481b88a61ef240bc917123e28221d6c3070f7901fe5e18a6500fd0bbe1d68fed05dd06560ca8050824b2ed4055812508860442290c3070a4114fe3248c4d09cd0f261e4853f06ae) (q (ReplayFast.packedGroup 6 0x2ce5a680b30aae1a2c0f38821041d07ee7bd82f083032f0418a818083832ecc5da8bc1108a06fc5e081930a62010442287bd05560c5c04382930f9606640f4416982d20f7430483c8837f109424080cf011e08aa0ccc1c300e905e65e08bb31ef61b046af81690c2e07ac6f3821502d60be478187751e3205e417d847f084a00f41fd41918f8e21843b5873903071fdc3f841799bce40647f68bc11c92177c24385650eda119c15583af092600920b9c8951bf6120a070c6bb17690376468860a80b32f0402d8bbb01ba01640ba817902ee05cc6c58e0f0ea62ee4326864f1bf62ed41528143027e0dac7e58bbf032612ec7398f0f1abe0e4c5d984771aea1aac237864104b60c2421a857d11660b7c2cb8bb907ea2864474851115be379c7f6816b05e61ca4070827f177103860878f7b07521cb43e68975042a40641418fb9033101660708bbb1766037402d805908ce0c0439680a103f501666af8393086a2eec5df80e1176603740c88dfb1c061a4c454846f0afa064c7f68f47091622c45a683f51f96016c7dc84791bce0b9c44a83091ef6016447484e111622d340508651079603f43ae8791170e2e343b182f715ae180c34581830a3a12dc3f84059976a35d402c810f00961b041528f0f075206fc25d8e730e5a0b7c0b589750602165c179901908a60ef41344191977609fc070c753177103765dd8d5f072610d45d98e49095615fc06e80e1032205d40bc817702e6193c6c58e0f1bf635d423b8641115211bc12d87471ca21e1c16f8a19091612ac7248bbf1abe039447490190a222b7c7bd8de71fda1d4c0c985691e1e39cc1fc85c10b2e0bcc782830f0e5214143b684670bba0a320c8cbbf01ba2eec3078fed1abe0e4c6fd8e031e8e2ecc07087531e1e039480c848b086a3924255857f07ea3f2c34988a908de1d1c7bd81c109c20394050853b0ca206444bc860303d618241b8879283832ed46ba86410d82096c3c38e7305be0cfc2cb82f3077a0704233858083833ee423c81c11bce0aca0c8c4e10a76194436d860303d6182430640e181ba09fc5dd40dd8ea62ee2003c85b10f2207c00340c78dc2191a042c6b1098d002e367800b010a2e544564085977606440428281178502165df80c701ba14ec0c8865101c22eec51682a3010a0abc070819111d2031c06e8651177602145168c5b07aa2efc29d800b0f8e2f040c982a30d1a218c233821b0a52173c1f1826102961d6c22c80b2855f2ef430182f681bb064406387c701c22eec51682a30d1a2efc005886301ba2ef45a684e1055e052441180b30c0a1d8c34b88bd10ad0abe5dd80dd177a2d345df80e108f21f1c51682a30016218c42b816908ca0af206ecbbb018e2f040c9846701c202f429484eb055e2f0400587c7032602f423380e1032223a45dd886310ae05a43c187cd123e18ec06e42af866600920c8c7531771031e5dd80e100160bac0638bbb05d20a045e140c797820ba40708bbb145a0a8c3468bbf10c60a04063865118b61f343e78743177a0bdc4588b4d0ec60b5a063c7c7176a06445e080e1177628b417488e900b6043c1d48a0d12ee218c005868d05020a943a18bbd177e2d3445884790546031c42b87cd0c12062c15781830fe106460708bbb145a0ba41408bc105462efc3a181390b86218c5de8757032217e417bcbbd14d21832175cb9510c6186442981690f9e1f441ec808285d32ee45dd8bc1097d0b5e3f881830c05086e10d83eb08a60d0215ecbbd055e29a42c442b38bbe3c12157cbbd02d20acc30183df0db21e2c3b185888537380c3554289857e153c28d42698abe092a12dc693112906060c08bc081c3002c43180e117861f4c1d840e197821b3c0058863177603845ca8c4d0c32214c0b487cf01fa0c7c13d8bb881c31b3c5dd8a1d05461a345e08bbf10c6096c5dc8269148e29144978a39126e0a240b480e117762f0412d8bb905020a3418b831903a903865de8b4d05362ef40c28bbf09c22d343678a1d054605a415983df0f161f1c3468863063e2e1c070810d0cce1624107876b115e1fc437a8ad90ce10a2600588630f8e1ce2141c467051a0b8c18b8319076e17da134cbbb1782096c5dc82810d9e2874151868d177e218c1348169050628743678467051a101c18b831902da0a22141cbbd169a0abc5df8bbd09c22d34190892d124e0a0c4bb866710361652157ca0d053725dc07e860903160bfc0594283925a05a45df87b907ba18240c582d684d3002c43187c70e7103863678bbf10c6182430b83dd01c20e541f3875884b7153c18a831a844b0d2c59c850683c724b447883dd106d076e3e98b8f0d9906fe25582e480171f1c0054127824e0c920d2c8a30ac9049e0d2812683530bcc3f541239e06048a0cac895116d06062a7831a824f2adc55c83e7089e075a070c14d01c1048e276876e822f16dc14d40db86561302060c80b100a14d205cc807100214d2052cefb1aea040c5da876f0d723c0c1c683c3067d002e367824310c6016c5dd8a1d0016029419088ef11d223b45e08bb903262efc3d38571177a2d3445881170e021c2437d828311f20302052c87d01722f040c98b8f17862e540058bbb143a1a3436780a507c205b432c8bbd04362ee448f80da814b02e40058bbb143a1a3405289ff024602e40528bbb13fe2f040c98b8f1786) (ReplayFast.packedGroup 6 0xa4c10080bd0e3e155c118823f00c618d40e181c704ce0aa405685d9005101e66f3873104aa11bc34980451ce61d1c36988b31abe37ec1738895067e01e209cc5911785049e0058006823b2e5447483ca81771c5402240b38016001a025c04b008a2ed45e08193178614c4052c0870986029a03ccf03014901b640a838680972eec03c8045176a2f0402588451df601b45ca8f7b1bce1cc46ba810308de064c34990191ce6012418488b301663c0c7f680a4816714c45e180b309860be2052c00109ba3c3c33c8775177e2ef41fa8fcb053e3d1a03cc5911785012e5df806d177a0fd47dc8bc3178231345ca84ab1ef6379c3988d75020611bc0228bb50d823f2c0c98693203239cc02585911785012e5dc8f0f09c2122c7f680790d9e08d46af82151bf61c9c1e1816b0096165c18482e505e602944228f0505f2177c05e8e4880f32ef45df8bb91fda23a42458f0f17862e5403c83f51f7231343e38f7b1bce1cc421a8d75020611bc2be8fcb203239cc36580490cae102c1848a39148a22cc1d582df1bf6165c05982f3014a3c1405d8e49017b205418e40bb9ce614c40208d751bce2ef44588b4d0f8e2ed436085df1abe218c34688ad09fe08b40f687f115ae1082052cbb90916105405240b39bce35d40248bc31ce60cfc00b85d7017502967ac87290a0a0acc7b085c50b4a0712036c7150089012608188951bf620aa022cbbf008a2f0c3e987a71775011616b8bb91766011402480a517761a345de83c70f8e1dac5d986cf10c628740368b4d09c212f408587f103d618a42ae879b032102c60f5861702e102965ca8b8f17820a3418c831703a9020e3b884a080930b5c5dc8bb3008a1b3c5dd8a1d0d1a042c024405189221e0c32e4049863e25dc4b982b8808b35741c984351bf6380c08e846f0afa0b5c7878bb917661b3c4318e731782379c349819305ce225418488b305be012477d85310cf213745dd8f47143a19d434683bd008a05ec0288b8f172a2e345c390191fda0f047e5808317820a3418c831703a9020e5de8fb91ef6061435e855680a32f040248bbb01062ecc5dd82d717720a045e0846705ae2ee45d9837f1776287443186cf0d1a05ec02480451aba0e4c6fd8e03023a11bc3498de705ce225418484350afa39cc45982df1df613747a383bd00da3c3c33c853103261004369815f176a35d47f680b11ef60c7c0c5802d067e02947818f1904c202f405985b1043e052402840bda0323eec1348fca8163057c3e440839766287443186cf0d1a05ec0228bbd169a01b429881930802057c158846d0f1a16240d0818b05fe02ca028c59b00dd01266fd8bc103260b5c5dc8bb30d9e218c51188e9177619d4346806d02f6059c233852900922e5405e84eb0016241c199832f13fe12c2024cbbb17662f04024842b016101265e082d717722ecc51188630d9e2eec346817b00da04e433a8f4711d239cc80c891112160d1c2e1808307821f3c02888530342062c151812700910a8e151877709650a8e5d98bb911d21d3c5e08467005a3dec6ae83931c06047423786931bce0b9c44a8309086a15f445982df1eb23eec7f6833f05463f2a0b3cbb317761a345118bbd057a059c0c38602824f049c5d942d78b222f0c3e987a717750af65de8bb317761bf434682f709f505de352873b02ed0ace7ac85d51ec214143a88564855f362c39f8d888547083411583bd0cc9045e7878f031e323d6426e867904560ef47b08fb91eb216942a0811705e10a7e7dc8f0f1eb23c0c1158f191ec21b9c2d288a30a82045e7dc8bbd033204fc2ba81168507362c6c4866b0e7e12ca134cf591ec216942a08f4709f22eea130ce491e1e2ee40fd88a3071a177a10dcbb51aea086a08bc4b3022d08ae7878bb905e601620ecc87d03b1086e1c6848883f73c1478c83e883c719543ca41d79cbe20c472e41c18046008421e413f827e050c1b541b18292052c1b541998032006c21e40598d7219540914007800e01645dd417997862da403f405997861f4c3c48208800f001c100875300b105de18681f082d31b6c27081ea80b305a45dc86510c9e001c5e08531177e2ee40c98177078e1f8c324881b00b105de5d98bc10a62010410f40a797822114053416997822ecc0038bb5108a04de5e08203040a029e21283ac80f328840eb405986f2198443e87c70a7618142ca869d014d001e03c80070c9e1d4c5dc400780f21d4c5dc864d17762efc2708bb3000204fc0a1836b1e1e165c5e08bb502ee383c0ba80e5000e01645e0853103262ecc5da88450082084c21287bd05560c1c14981990f9501660f5871b0ee601645b98a3f106e078c5778aed12da05a41f88ab9143606c202cc0591df62ecc5da8e731abe0e4c23b8d750d5611bc6fd8641112a0c2445986791782064c4228179177501e65dd8bbf00b206045dc84e11e1e3fb45e08bb300023bec6af83930f8e039480c8fcb03821b7432881930db621f46fd81eb042a1d8c38d8773078e379c12a8693008214c4173846f112a0c2403c870b108a0be409b8087084904de17d85530e6a1a3a03ccd730436119c1828fb90cc202cc4238e731166137433c80790d523d6203cce730a622ecc02086931bce21f43e383f51df6357c429829f0e7a01e40f38821026e0e640b587291e063c640fd421b9782064c0728815075d))) (q (q (ReplayFast.packedGroup 6 0x28fc0ed8bc318da2e54059806d108a00ac0078a3f0326076c5e18b95016601b44228c6d12da14c402082150ee6029c41b8015019e192419087790e061782015c3730ef21c0c29786430b9e0a5c23f803d0bc1002618f8009005621143b98837057e14fc190831707e21be42ec85e08013003c4b68b4d0a62064c5dc88d1147e076c5e18bb50dba0024267872307a2282c39587cf14d21d8c5098a1b0c8a011462682c30bde0afc1d583950a92063424b80a3018501165da86dd001e2ee44688a3f03b62f0c059828d0c9215242d98516800f1f1c003402b8f7200ac0cf40079776003c0038b9501362ee402280c70c121dac27081eb0c2e1dcc27140459776003c0228bb88053026c36e81f90571001e3e38041000e003c0148051177501b65da86dd047101461e38bb911a228fc0ed804500a20bd4015819f0a32074c10886f7171a1dac4308a3f17862d344b6819f06be1c0c5c381cb0ce21fc404e8363043208ec0df83ae80a3138417a81ea808b0f1c1b940298d9e2ee40078385078e1ee43bc8bba8017228c10d83e8800f002c003400f9776003c5df804500a2003c5df8181177200a436e8b8f00da25d4523877e808b03945de402980a2003c5df87d3008a2f045da8845171e01c404d82dd044a0d2c5de85270052044c23381930e920d3412b84eb0f6e0c5c3ec82b904260c1c5dd855d016e20ec0e7838880e301145e081930a62003c0288bb5171e2efc0388715008901c65de80a502f101b6007802880a32efc5ca8bc1001e000c014cb690fa61f145dd4013978616c4056400f9776004c5df8029177a003c5e084bf17720f1c43e87c710c21ce43c28168801f2f045e18045176a01b44228051040201c40df82fb076a0ebc120800e80e32f0c10081bf0c4d01b65dd8e731aea1ff45e08bc3008a2ed40098dfb1c061aac237874711663dec4228051177e00a45de83f51f7200047e59019097e11e45dc8f0f1df6137433c8fed010e10947a383bd022e0cfc036824b03260a4c02085310f7a04dc03887ca80db1a940c2889500cb357c320405197822e545df8029177a004c0328bba805300a45e085271786119c0c984e9062e0c640ea4029802601240148bc1178601145da8845051a0c5c0ea402997822f0c0228bb5108a119c1478bbb1782004c5df8bc3008a2ed45ca80651f7600a477d8e731aea1ff46fd8e030d5611bc3a388b3097e3c3c33c806d0f8e026c0288d5f0c82096c19f800109ba3c0c7a380590eea3c642f585ed1ef621142338fcb203216c405e8bc30b0e15dc05640bd817a17247f682691146064c33f81e10a2502f65da8bc3008a021c2d88fbb1782004c7bd88450a4e119c7e58bbf20320d0c3da83b505f2037c0a9883904663fb413488a30cfe0e640f38acb0c5501963b587c7013621845a683bb078e08d415c86230d06060c2ae4029802621843e3806500522eec356887d148e1ce405dc7830f9901e63208680805301145e18bc100522ed4422828d062e0752032cbc100f22ee2014cbc317822e542938467008a2efc00987c70092026c5da884500da2eec028802900ca161c17c840b02a61d2c06982d3069d01965e18bb50b622f044228b950a4e119c0568577017608540ce81530e9620e407e833305a60194273830301a607340e780f48177021c00881e8815b2f0c1a18275022a227203cc4bf177501b65e08bb9097e2eea024c7c70091012e10b85c0809321f43884029897e2ee41e383bb0de1004e5dd8bc103262f0c022802900f2004c322804900f201145e081930159012618d84b107c201b2009c079002601145df804b017604e45e18bbd0052049c5dc80490642100c479881b177a2f0423f8b87171a291c36e8b4d10fa05a43b18549089614f42fa81be809301145e08193177e012c05d853102722f0c5de8029024e2ee4523832f00922f040c98045015a01e2024c6490a5e230c5e08bbf148e1b740c981270a6221f402440ad8a622054261808b060d01e60228bc103262efc02580bb0a6204e45e18bbd0052049c5dc8a470dba21f403c8645115e0094272832100920cba03cc04b0db621f40098b87171a01145e08193177e02ec298813917862ef401481271772291c36e8b4d00f20c843dc881b0ec61524052844a80f3012c43e87c700262e1c5c681391772291c5e08193177e02ec5de8029024e14c403c845309d6173c321843b15322a7440c4079977e012c09c8bb9148e2f040c980bb177a00a4093832f008a14c40208b4d00f208b40d7407982722ee40258bbf148e2f0c5e0819301762ef40148127065e2d342af887d008a14c436e80a502f9012602080a50aae05f40f38820802701145e08193177e012c05d853102722f0c5de8029024e02b477d8bb91fda291c36e8f7b20320354190831b00f20124322801307c201b2024cde70e62012c05d8bbd177e04e45dc8a470dba035412a846f1782064c02280410a6200a4190831b0a9a40645e18127015a3bec7f68f7b00f2149440d8f0f05222d341fa8fb91f9610d43498e731eb2157c05e8271014a1c7c7a38d730732012413940bd9ed23dac2118419053a03c2056cbbd1772291c0208b4d116223a41978905045a1bd2014c13917722f042988045008202ec025819320322f0c5ca8c4d023a3dec1e58efb0dba291c7f683210faa01e42eb84ff102a) (ReplayFast.packedGroup 6 0x291c3e6400b8e2605da002cbb3177a2edc1168bc30a72004400286c30016080c10287ef031e00e443e85230471002e5db822d04662ecc0e1800517861b0c5de85b117821ddc23383af00c22eec5238b9501aa12bc43e861e800b00145db8bbd046608b45e187ef007217a41058e5d002208140c7853902c606dc0ef81e5052a2ecc5da8d5d072638d41138de7059219f43d6801702be0b7c10685ff1ef639cc1008e49040635d434985b103863eec5e08fed0b220b8c11486e90bda3c3c5ca82d3025a2eec7a380a30bca0f3c0ea83bd1bf6108c2e08f590336167478282d9050a35d45de85391bce3eec71a85fd03de19bc20985c504b2004c005887280c32ef40b185b100c202cc42c4005976e08cc116823b17662f0c5da8fcb1ef63d646ba8d5d1bce0b245de869302c616c40e18fbb072638d41138bc11fda16443bb84670452081c0e58f0f1ce60b4c5dd8f47172a17ac2f68e49020606cc142837f000a060c1a880a3077a37ec0b48091033615040fd85c51e9a004c0cf8fbf08a204c4040423b845a070c5d98bbd17822eec0ea820684731fa41714233976608b45e1823310d208141018bbd03862edc36782e3172a13f43c287830cba2eea119c22d03862ef45d98bc11776081c5ca8491063e1e143c180fc8463185c3dc8694845b070c5d98281177508964b98188843f1b0c10f41218e42048210fc87d059d02b66ba8bb51aba0e4c71a8227176619f43b480ad00a2075c43d41778d0a05da10ecf5d0332222a056c3931c6a089c33e8769015a01420e1cbb9176e08742c88bc282e310f4289827d0499040e71a8d75020638f47248e511aba0e4c113867d176a2ecc17284d103860f3a002ce351aea040c71e8e51176a35740b8877d091e0014142866b079d05c60818e3d1aba2ecc728877d091e075c0b8421d977e2edc5dc8b8f04f6164422984c1177502ce05987968357064c0d540b3977a058425680b284372f0418a828c84332e547dd8fed00263dec372415f844e057a10bc10d0fc20dd20fccbb30d9216620f6c1ed177507ce71a8423083a07b438e40919c6a3574173888701222eca0f6c1d70c3603ba0f3c1631f71078e1db830683c32e5432e41db81fa15820eacb950a29074e7878bb9116619e402c86b90efa075c1cc41cb9786175c10085b1040e01bc5ca837e82e70b9435a84d081033d647a68f5d094e0204211841d0b9607c40b941c583f63d320e1c2af0ec9066e6ba8bb51aba2ecc33781671eba3d340fd82830625064619485a9041d024610e8145012105ce7878bb903c60ada0b8c463079d03262538081084622442e540ad8cd60a12048ce350b821d94189408587e619ba024cbb51aea1b04056400792da001a015ca4312da0db2003cb73000d00a655c8ab7050e1a6404240158d7e0d12003c8d1147e1842000c007177a2eec5e0800117720c5400a8007177a2f040008bb9062a15c200ac34108a615e2000cbbb001e25b400a8007177a000438a401597862e3c2398bbe8003003c0008a430dba2eec4b68015172a053c47888f30f2200a200ac007177a2eec5e08001002a119c203800f0cda0a3418c828e802b003c4b684bf0092119c2038193001e1a8c43e87c71486149c35b8bbf171a06443024001801e2eec0158bc100022ee40038bbd062a15c2000c00f177625b45df800117862e3c23940139f7605c2000c00117822ed44228bbb001e001c5de8bbf038a119c14740018002001c38a8bbc80032f045dd84bf1e1e3f2c0078bbf038a25b44688a3f16e6184417a87c7000e2ef42338fed1aea1ff45da86c109523eec00088451ef609fc77d81cb063e357c028846f0e8e1a4c739801502e622cc19f81830cf23c0c0e187750b3e15040098d75001e2eec4b68007177a072c18f8d5f176a1b043e38bc1012209fc77d80510d2605cc739833f1e0628fc17a80150bda17ac02081930a4e12fc7878bbf11a22dcc308819b07e2287c374867f0de603242784013902617143dd85bb02720b0409384551fca098c33183ed07ee004a0cdcf190642042c7a38f4d1146066c1b5409197822ed40078bbb000e2ef44228bbf038a0244146401581a61be4478801483972f045da8845000e2ef45dd800f177e07145ca828d062e07520e2c2f512da2cf423a84b8838708ac7a3402b97862e3c0154191970e2e542e7843a82e305c422b8455024e064416041bf8d261b520d7c127058106a60938036833f05a47ae854102d6067a0d0cf5d027e222a028c69300a1067e2db85c510c9066e2a386e883230f140c6c5bb1f95062e7df817083073c3c5dc85970caa13720bec2e10b7105e614585b882e30a2c7eb416b9ec63dd20b4cf610b49059e7b08f7482bf10d42be4153a02e16fa0a4d0170ad504e680c85be826f40642b64127a03215aa08bc3a90486126208acb8f178502460488bbc81b7036c5e1410b857e14fa07ac6c7177103c63cc8bbc819f026c22f40bd82162eca034c97700d1020e3b38082816712745de40b18406054a056c09b07b5029e1018248814b1b8c0f940a3835208aa04dc2c9078501c639280b080a3066c4544045877a167a015cbc316d610b200ac09b0571002636e887d0c45001e5e08bbf001e076c5e185911776003c4b680070a6201040c98bb9147e076c5e182f50012001c0078bb912da14c4020819311a2)) (q (ReplayFast.packedGroup 6 0xe60218201177e2ef40728d5d07262edc0078e35044e39cc10283f51f723d645e08de70eee005c298819305923f2c3eb81b31166083402d842500723dec38f88290a5a15042db818f025d016e0218bb71782080c10283070f79010e5dd804317721d4c5db4043977a02c45df83c701b213840ba8bb310d22f04034848108a61b3c5db85310326044415f864903c62edc5e081930d262efc5de84e101620f1c0ba80d90c063d1c06780691f96120422981811ce635741c9800f1c6a089c0728bb3143a026c1fa8fb91eb20c6c18c83071ef6084c03881eb00b602f46fd809d037e0b4433e81d9116601ac6fd81bf1aea099c2418d890cd603ec07c888903a21df4021824a80d708ac11c85410b6e04e401b8127047e1eec2e2866f00d63daa041cbc10a62064c3244013977a0fcc0418013088a2dbc56e8ad9073d04465de860306f220941078c730ece11143d1879f0a021fcc3fc8856816339cc5db800f1c6a06045e087771f962efc5de80e51eb23d1c08b8f47176e06046ae8393001e38d41138e731bce0b2433e81d91782064c34985310eee3f2c7878bbf177a039404d83f51f723d6409f8111047204c42a1854d1ef615042db8139006e049c11f87bb0b8a02c433741319aba379c1648bc103261ddc5df8bbd07ea3ee47ac831b1ef615042db8139006e049c11f87bb0b8a19bc0b381ed10523d7400d871f1116392419e865f1df6226208bc4b3022d04be09c827e822f35741c982271bce0b2433e81d90a5a22cc3498bbf177a0fd47dc8f7b0a8216dc09c8037024e08fc3dd85c50cde08ac1338dfb05cd04466ae8393044e0b2433e88b30456099c6fd82e6816320a41398295085101a65db81811aba0e4c0078e35044e39cc5de814b019e35d45df80e5075e169c5e08117076e0ed406f82ab0a9a026c2d685430262014433e81d91f963dec5d98869078e3d1c78786cf09c228741fa8fb91eb21a4c20187bd02da0c64183806907521d14058861300e207ac72481cd039e053448f865f1bf61564793863b090604bc77d82670222074c35383d70472222c7b485411eba19bc0d441179aba0e4c5db800f1c6a057c5de814b019e2efc07286271c9202b40c08e731166077c2a985d117823f2c6ba83af1e8e16b42d3809b07ea3ee47ac85310d26064c2758f7b0a8604c40288dfb0906051a05bcbbd0a8a004c10740699782150c18b8319176621a43678a1d042614ac4bb87db00d20ee40f4812f088202dc3ce861310ae073c08b4175976621a43678a1d0c720ee42ac817500e1052e5df8bbd01ca0ebc7a385ad176e06047398d5d0726003c71a822707ea3ee47ac8bc11bce14c40c987bd059213ac7e58f7b063219f40ec85430a9a1d141398e49004a14b432f83330662150477d871f0b6e074c0a5418388c2076c0f540d997661b3c50e8689017a12340c3841a81372eec5db809b03022ee204dcbb501362ef4067cbbf09c22ecc1e3875506d1026e5dd8bb717821ddc5d9875317722ed43628a4702063c3c5de80cf01b23f2c6ae83930e0e35cc028846f1bce026c19686930dda2efc1fa8fb91eb212cc0078e35032a05cc16f81831bf60aec44282f3035a1a4c5d987071aba39cc33d41ad845a07ec33782d90b6e04e401b8127047e1eec7bd85c481b32f0422981930a622ecc5da86c5177e2da43a98bb9148e06b43248321076628745dd40cf9aba0e4c5d98bb50e0e35cc028846f1bce026c5db869317821ddc37686c5177e2ef41fa8fb91eb209745dc8a47020622246fd80cf05ca0b7c0c180d917763d1c259852d0f7a3f2c18c8f7b0e8a150472485b710e204e41fc827f806e08ac13f8126835b2ed443e882e81b32ecc5e0825d17722ed43628a470a622efc0c985cf08062da453281ad002603620d4c5b701c606a213fc6df047d09f62e282798f7608fa13ac51f1f7509ce2fe841902ba20320d4c7bb0351051e133822b047215042db8139006e049c11f87bb0b8a19bc0b381f3028d096e0d2839d04b5006e011801b040209ca035c9a3134201aa139c2a50bae02d427942698d4e099e0ca82638fca1854247426183820664142425b834a0c8c0fd425983e603267a380c8845b3c3c5dc822d0466093632a86a683f73c3c5dc888f03f5092e724865e845308a43a08168828f07147ae40c98496051c06441c59e1e0712125cf471776129c27b80c99e1e03245dc41af9f961a4209bc23f026e06ba0d4c23f026e06a20a5c66f027217140a5803683f7069432a81fa84931a44120414b8f7608fc0934145976e37ec3498278805705140a5802a842f2f0c0848216837f0e4c0df8bb684872edc3fe829a84833f9c1d041379fca04da11fcfe5074104e67f6813882a73fb40a9423b9fda11ea0b4c50b02d108e61de816884671ca42ce422d8a161672114c50b0b3d026e04d830883f7121c2b2402980522ed2048c0910da105de0fd8176833f067c5df421f8d022eda105c21f176907ee02884d6838701446fd848309ae070c5db41df85be060a0ecc8b30366060a0e1c693116d06de51f87b9140901ee5dd8bb3143a25b4367817b00f501c63dc807080a301445db419f96e6004a096cbb71bf604b20c7c2c50a9e13942c184e682ef1a4c387412d8d2619da090cbc309a63264266410382422ed2059c00f176d02060ec8bb480272efc55e87c08023) (ReplayFast.packedGroup 6 0x1ddc34f804e80bf2efc5c7805f02aa2eea038cbbd000216c41008467000a0a4c294807f02c60ab42134027800a0a4c013405f800a04440708bbd08ce08042d8808700f601c4183883904a6017a038cbbd00060384038411181c22ef40018bb517762e3c0888bb9062a01c2088c3cb064201c2070c5d7177a119c00185a1076a0edc30e407b822201ea036c96d16e6234451f8bb501c201b432887810d4621f41858461034505d61be8bc280bf07f42d7404f84ee0a4c1f7805e803f0a4c0c98429009d006600c801f0042017a025ce35009505ce5da8d750d82014209fc0011c6a35cc121865f0d2604fa0b5c2bf055500ae003878f106e00ac40e416796e625b40038672819328fc064412382461ae413083f880170654005415f9786262c3f384d2829b1ae42b387c30499052e33e81d882432f0c3ee809112ea2e3c09041478a62130a000c00100f5050e0f586bf108104fe6b98bb51c6a099c3be848303ae16aa076cadf12a203b2005ce3505ca002c0b9409f89860c1a048cb69177d020e5e684ef0a6e155a006c5b10019001603d800480ff1ba404f80f080fb003c5df8bb911a201ec002881b010602442ca407b97661b3c0078bbb00fe2ee403d8bc308ea01f203dc07f1772003c51f8bbb12da2ecc50e859308822edc03d828d177901ee0078bbb17661a345a68863030a01ea03fc07f0b222eda03fcbc30fa62e3c5db8bbf001e2d9c03f8bbd17821ccc0d54137852601043104131835e0902097c391046504b608981a681f7048c353866f111617147ae84a705da16f40be813901f5040e2de8102822f28fc4b683f0820708fc348823b020504460008bb682073f84177803681f708fc0938037806e2e5416040d98d4e3d6406c405b9eba2e5402d83f5043103e64478391111501c60388bc081d719a407540d981b2050c7ac8f47177619bc0b3821d096503b631e851081b33d1c09186a71e8e2eec337816703420fca068c82b04cd009e5de852902c6009c1fe40cf947e23a450c80c992da283a05ec5c50167204c068816a816311d419540ad8642281204ec1c30ef9026e35f83d08123003c5dc8a3f177e234441b82cb0c0d01f65df800f17862d9c5d982db070a0caa038c46704ad003e0078bc3177e02cc5c7800502aa2eea037cf0f05e608b2025c1f3081a07040d88261009501ae44582610b8101a62de85bb02a60b040a48059847e090413a869080273d1c0e28f5d0191003e5dd8bc100262edc0078005172a2efc5d98059097e12441e38bb90f0a078202ccbb71782004c626805904f62ee202ccbc1002639cc6ae8393176e003c71a82271bce0b2433e88b30366064c34985310eee2efc00283f51ef6000c2f585ed189a2e547ac8dfb05ce099c10680691c9204b42c88f0f05e601bc1028203060e09b47e58543004a01ac1398fb9045a0b4c7a3828500b21704038406f81362f040098bb7001e38d46ae8de705921a4c7398193177e00146fd82e704ce0e4c113867d1166164478782f300d239240d9820d17662e541bf831f0a621ddc50e83f50d9e3dec0018f591f9601ac7dc85b100de1cd403e8bb3063e25dc50e86cf17822efc43e83cb07a212bc3b9861f10221bfc123407d9aea02440fd888f02d202745d98f6b08461074259898f00fa05ea04ec05b038a3d1a04dcbb70b223c3c0348bc1002639cc6ae8393001e38d41138de7059206cc33e88b30d26064c5df80051bf60b9c133820d172a2ecc18f897706fe14c43bb8a1d07ea1b3c7bd80030bd617b46268bb5023a291c43e83cb08b60f4477d8103085e0c84257860906e209b4085861f0c023f2c2a1802508520d5c493891506de3c9c38c8f470086079c4064071838a016e7ae816b0b8a016a035cbc100262edc0078e351aba379c16486931ce62efc0028dfb05ce099c1c982270cfa22cc2c88f0f05e601a472481b3041a0fd47bd8003172a3d640358bc100262edc0078e351aba379c16486931ce6064c5df80051bf60b9c1338393044e19f445985911e1e0bcc0348e49025a06cc106853107ea3dec00185eb0bda31345ca8f59023a0f2c77d83210d4e09b47e5854304e608b42a085b702720b04093823f0f76171412d866e80d735d404881fb111e05a42a085b702720b04093823f0f7617147a3819a80d32f040098e731aba0e4c5db800f1c6a089c6f382c9036619f44598693177e00146fd82e704ce08345d98b950eee0fd47bd80031eb2072c7a38fb90b2208ac11c854100d2006c414866f0b8a05e409c82c1024e08fc3dd8fca80d32ecc18f89771782064c2988a1d0d9e2efc5da820b148e21f41e5845b07a2040c19086090ee6042c30080ed124e203c1c7405b85da129c0be85bd026d010e7ac86790d7208e42a085b702720b04093823f0f7617143378167084610747ae81f104d2222a009c01300862ee410d8bb68087004c5db8043040a080c171404380262f041038bbb05022eca009c013177500e63be84cb04cd004e5db801303022ee2009cbbf177a1384021820101ca2ecc6ae8393176e003c71a815f1c9239cc10283f51f723d645e08f47007212fc1e38869019e05d478780ad1bf622cc0df81df00b6114c21280131f96084429681eb03f23bec33c8f7b0a8216dc09c8037024e08fc3dd85c50cde08ac35c81990bcd016e0218bb71782080c10283070f79)))) (q (q (ReplayFast.packedGroup 6 0xf1c12982351142029c0178307007a03a200cc04900f631340cd83b50b62022c007820117722e545dd8027005a002400d831f05261e9430e8253014e0062019cbbd1f720fd41e388a11df602b40e1877c80130f2c4798008803316c404581e9176a0a4c07b803d00320c843df402d97762ee45df84e1005900662d882010032032c07b8bb5060607a401e803301d6011a016c071176d009e03d80491776003c5df8c4d177200b42708bbd001a009a016c04917762ee45ca801b063e39cc2f585ed189a00b40248bbb17722e5400d831f001e17ac2f6811d07961b745db8321005e064c3758041009e1a1c0ae823d0b4e020c073402d80f638d46af8393044e379c164814b1eb23d1c33e88b31aea003c5da86c105aa05dc1158239052608047bd802d01e603fc13784190f4a00fa016c07b1c6a357c1c982271bce0b240a58f591e8e19f44598d75001e2ed436082d502ee08ac11c8bbf010e009c1fa829317763f2c1008f7b1e1e01d42d880cb02c614a4127803502e200ec016403f8cde3ee42e282d9019100b677d80fa803701ec0248f471776003c7e58bbf040239cc2f585ed189a3dec5ca8e351e1e2ee41f0802d12e625dc0bd8bbd1f720fd40218049177631340168bbd04020f840bd897712e6175c0078bbf0bd617b45ca8bb9015e00fc08e83cb01362edc1908215078e006c42281530eee07a4082844300aa0f342988041011a02fa01fc049016a003c360807b177631340168fb904020f840bd8f470bae39cc2f585ed1ef62e5471a8bb91aea1ff4113803f00f638d43fe82270092003c3608bbf177631340168bbd07ea3ee4031843112ee25cc7a38fcb04e239cc7bd8b95177206240998d5f1df601440a5867d11660274056403f9bce0954149814b0cfa22cc03a86cf176e006c0c986931bf620ac13380ef023e14c401f8153012e023c0ac4043976a35cc5db811d01361ff477d83c7044e054c6f38255073a37ec0a5867d105622cc021408f882e07ba03acde71aea01ec6af82d502ee3ee47ac822b047215046f3800f00f603242e2866f01663da438b841d038a07d40a98df907a5017651f8b9512da15cc468814f036e12bc02bc1f7133e023a024cbbb177e2ee402480d3176e01c41e3819300ae046c4688a3f189a2e542708075046a0afc0a780c1095e188a024c07b0402034c5d98d5f1bce04d41388e731c6a1b74024877d017a09bc5dc8bb70bd617b4020805d02a502f636e8bb50d8235d4739807b1c6a0e4c11382c90cfa22cc0a582931ef61e945dd8f471f7212a41158045028a15040e280bd019104d60698bb302362ee451f85eb0bda2e54017814f00822edc02e804f0b4e054a08dc96d1775034e5dc81d5177503267e58bbf177a3ee41fa81a480eb2ee42988075008228fc4b684e700b60c8418380d30192287c2f84035977200b40cd88a1076a085401a402785262ef4013819b076a00d2077cf59045608e47e58bbf1e1e2ee477d80ad01b23f747ef85c5159603bc1cc811a82672ef464788e911622b7c207823501fa18dc05288170a2102b67ac8f0f0456036411c80ac82371a9c4458f5d094e15bc2de80fb0b7609d41248036821f172408d41018752291c0874083826a04cc04140f78402174a078c29302ae0772067c075001d031e43e83648133175c0aa812d05f206740b7822f08b900262308008811f2dcc26d407d826e03c203acbb7176607540c08bb3143a045c19081d5177e001c26a807c80bb01742198bbb03aa2eca02ec531147e31345ca805d00ea07545dd407597660a4c04780951776033c4b68075072e01fc04c869f06b20c1c0638a050c8a085437182510c122efa03ac5310326179403a81bd060e05741cd835c80bb01740ea8bba80bb03dc08085eb0bda2ecc073814100ba12d2056c541015906962db81a4815b16dc05641a584f200da0a9c2930326010429881b4827306940a686a71e9212fc78740ad84fa00de01b813902a5016e2758b95015a139a001c56f0006016a03ec07d176d059e51f8166834708040018744813f30d404f41438f72050a0c1c235030506862338003051d04be097822c82ef05dc5db415f8b621a6c5e14127822a057a049c0930bf503e607c81c4801738d40054037824e00da0a4cdfb176e000471a82b4824f05240018126812302445e140fb800603ea058c0b11785010e00180428273000c09c419b800615ea045c0030115065e001874c832b000c103418f88ea2f0a0c3c335178506163188bc282fb158c5e1417b80060d420bcc0030b01055600183ae825b000c3134113800608da088ca731785040e5968bc281cb2ccc5e140e392ea2f0a070ca651785024e53a8bc280af120402b406997861f9c4be809280bf173428780b301c601a47e5400397822edc0018bb500be03845dd80e5177d03865de86dd171e1c1438a405f97762efc0728004809b10942354003800616445db400397762ee400182811765000e0018bbd01ca2efa001cf470d822ee45db805f0502357c0008b8f12ea119c00184070d6e35d40288e731c6a0e4c11387d703b222cc724865f109a3dec3ee8f0f0e2a2efc7e58113066a039409682a9054e188c7dd8efb1bf6286c7ac88790cf2190403c864b024600e406c82390d4e171416c81790206012c0094027977a16c4233804d032e009a027c07b0402) (q (ReplayFast.packedGroup 6 0x19bc1158f46805300345df801517720f1c56f88b109c2000c0c18029001a2ee44748a1901da2b7c3b387ab032100a637a8bc10012003c5db8bb9002a2efc0138bb5108a1094006803104060c1c3de4027801a028435683c701f9006e00688e9143203b456f88b1000637ec0df82431abe35d4362863f0b16018c0c886030ece012a008c00d177223a400a8a1901da2b7c5df8e731bf601ec71a83c70036392432f877d0072075c34281910c7e18dc0088064803700245dc800f17822edc10080270bae1f340628196802b2f045db8193001e0a4c0048029001e002400d801480532ed414c8777007e03c40208531013e21140338557084a0be41638521022607bc0e481c7024a043a00dcbc1176e064c298809f108a013200ace731ae6005403d8e350292095433e88b31e1e35cc02982f31772291c5df814b176e3d645e080031f723dec77d88e909161ddc07a84b30466150406485c50cde05347a3401580f638d40a482550cfa22cc029800d177e0fd47e5814b00063ee47bd80ad1e8d00265e08bb7001239cc03d8e35029237ec00780871ae6090c33e88b302962ee40068bbf07ea2ed47e582131eb2000c7dc8f7b1e8e006c109800d076e2efc27086171bf6003c0438bb5148e39cc0018bb710fa0f1c0f587b9002a050c328840902a21acc6af813f1c9204b42eb8625101e114c05b8bbe803708ac05680451df6150450c88e901da1ab406486090b8a14cc0424009832639cc03d8e35029237ec00780871ae6090c33e88b3029600345df83f51f96000c7dc8f7b00a600240078087176a21f40078087176a2ee436e8a1906ce2e345c388e9001a22c45db820517820edc5df84e1148e084c00180290036194419789050dd60594025401b801e0a4c0068bc1177e2ee400181eb0c120dc421b86d902ca030a004cefb015a3d1a001cbbb176e000c5e080cf08ce2ee418a85788007000c38a8bb6800701d45db8bc1097e2ee40068003143222c456f8bbf078e138411a8069172a01c405288170b69000e5e08009176a2edc422807b0532052471a8e731bf635d412184bf02963c3c5dc867d11661b040068f7b1df619e40d08e49177e3f2c0348b950bda006c02b8f591abe01940bb80790d4e096c0b480d90b8a0bb402c80031e1e1b0403d8d5f1c9201547a3400380063d7412c4071976e2f0425f8bb9001a13840384075976e2f0425f8bb908ce23c44798407172a2efc038cbb7178212fc006801306ed002636e8bc1176e00243ef8205040621f41718bb70e221c52004c0711772291c5db8195172a195c47880090e2901c65db84be80df080415280b50032026202ccfcb00b101960328bb280b316f42dd8059006d01ae7ac8bbb1e8e12cc296402d810e2114152802c80c31b741e8812b0011012e37a84df08a600c200fc5e5003d003603d8bbd000a012c0068bc108ce01f2025cbc1176e00140358bb500f60184422804a80d72eec5de84bf17721b745238069172a195c478800880d30654146820504060c1a031c1bf0486357c6ba854b148e1ab405d80c680c30a4c002405f81662eea02bcbb90026089418f40539bf6090c6f3805280ab38d410f81770d4e01ac07c4053976e37ec34980d080a32ee408a8051002602c2028c3270b0a0efc0c78093024e05f43dc89a5022d013e7dd818b031a04c401b404b977a119c01d87ef00c101267ac88290cdd011e0b18293048a171a022c2390e820112021c5d9143a0d8a01fc15d037500ee0028405177900d645980ac80272f0403d801304e200ec0198bb9020e043432e8bb30d82357c01a8d7500a238d41c98227007e08042338179003100fe5de83f51ce6052c04e807b17723d1c370897705521f6c01f8e35020e043432e8d5f0726089c0198bb30d8200d46ba80510cfa04a43788efb1ef63ee473988b3015a3f2a009c07b1c6a2ee4083810d0cba357c1c9822700662ecc36080351aea014433e81290de23bec3af86e112ee0aa472487db0cbe035c02181291772043408386f11df619745d9875f00f638d46af8393044e00cc36080351aea014433e8e490cbe035c3ed803b0dc225dc1548a1314363dec7878e730c4622cc43f88790cf22edc6fd864b0c8201e40bb8fcb0d4e004c233810d0c8e017420340139eb23d1c091822901b217142b785b7006e08fc00985bc80872ef41fa8e73116637ec3208177007e3d1c01e403f92ee28fc4688056807b3ee47bd80ad1f95004e0258012807701ec71a8bb9020e043432e8d5f0726089c0198bb30d8200d46ba80510cfa1b844bb82a9143604a43788efb1ef63c3c0348bc102ea176c081899d134e3d1c73986231f763dac26288b3029619e401d81291772041c03486e102ea25dc15489a7098a2024311403b9c92061c0fb88790fee197c7ac8bb71bf6194c72f877d00de01e409c86a70a821704445883d00bd00d65dc8129001100ce5dc8bb5079623c4004402f8a8219bc2e280c8804f08045dc8027176a0a940808053010e02d4016c4250131009e5238bb8803713841e3823500b9006603d82711ce63dec5ca8e3517722efc7e58049001e2eec7a3801b063e357c1c98227004e00b40048bb51aea1b04028814b0cfa22cc019804917762ee45ca801b001e009c0168009176a2efc62685b10336022c1da801900f616c410080cb17720c7c149807f0f4a) (ReplayFast.packedGroup 5 0x2f040048e73002a09540d9867d116608345db8193001e0a4c62680031f723dec01f801711d209ec0778f46802f2f045db8009189a09ec5dc4015977e37ec004801b00f638d45db8d7504862f0473981490cfa22cc25f814b177200445ca8003001a0fd403886e311e61e1420080d510d621743d787a10f621ea45228a39075604647a3891f126e00f41108efb092a22c40bf40118012009c5e08bb70326002473985ed189a17ac007807b1c6a021c0208531108a005c0048dfb002a06fc0088d5e802b2edc5e084bf17721a4c7398b951bf601ec71a826700220054032401784aa005c3bb80f1013e155c148806705f20794163817b179a007c1428095019a1df413b824a804f2f047398b95176e01ec71a8bb51ae61b7402984bf099201845dc401b976e2f0425f8bb9172a005636e84c900c100465db8bc1097e2e5402b8bbe80132edc2c88e73001e3d640018fb9029237ec5db800d00f638d47bd8bb91e1e00545df84e100223bec00d807118da00a400d80111df6003400a8bb9177e13841fa8fcb001239cc0078bc100063ee40a48bb700f638d47bd8845084a0f1c7a381eb00de39240138dfb037e090c6af87551ae9009e33e814b004e00d2014cbb51ae6291c121867d029622cc33c802d078e020443e80fd03d6060c327838b0d3a357c0ad813f1c9209c43be8f4703863624209813d0ef612cc0358028805b00345df83f51f96000c7dc8f7b015a3d1a014c6b9005d009e7878f5900063ee40a4807b1c6a3dec33e814b0cbe22cc3be86790c3609840f681d3046600ba00dc0111df6003400a8bb9177e13841fa8fcb1e1e39cc0078f591782000c7dc8149176e01ec71a8f7b0dc623cc3c2862f1e8e006c33e814b116602b433c802700f638d47398bb9002a00345df84e10036004477d800904223d1c7e583f500063ee40a4867d11663dec0a580ad178210943c288f3001e37ec5db86510812357c0168015177219443c288f3148e2efc1978f0f00223bec739807b1c6a052400684e1003619f445986791e8e3f2c1fa80031f723dec0a580ad0dc618bc0078f59176e00a435c80450a8203242e2866f09660e8c03b402d827e068c7244027976a00a435c80450a8203242e2866f03da1df432f8e490402009a014c00f17822edc03d8e35033209842f3877d0cbe3924013c0b50059006e08381091bf606fc1218d5f046235d2008c00d002a2ee45df84e100123c3c739800f1eb22f040018fb902922edc03d8e351ef628644748adf01da006c33e814b002222cc1798027176a211421283c7005208d405286370a22247c48d892302da044c2f1877107e604bc2a080c90b8a))) (q (q (ReplayFast.packedGroup 4 0x129c027400f800a025412780470fbe057a002c005005e003a001c00300a100fe0018120807b000c04840398006085a01ac00301b500c60018208805f000c09d402d800606e2015c003030d00a60018184804f000c2394025800610e200fc0030221006e00181028033000c072401780060d2200ac00301c5004600180e0801b000c08a400980061332003c00304ca2f0a001cbbb177e001c5da80091772000c006801108a61e3c351819f02cd00460048011178200645db812d076a0edc06f816b177e001c5da80091772000c015800c802300245dc800d177e13840038bb50dba01b40014007800600245dc8bc1019e2edc4228011062e22741908117186a28fc4b6800d177e2344270808700ce109406f8215028e08d402e8b73000e0a8402d80310b9e0a2406e88370c061dc4339820f06161a8405c87ff0ff6255c30b873904462174188401197822edc0c980091772000c2988bbf0216003427080cf108a20dc0438773084a08d402e87bc80132f040048c4d04f62eda004c753176d000e0018bc100122ee45db8c4d04f5000e007800300122e541e58bb5010e2f045db801503260a4c2f68c4d0bd6010429880f1013e21142ab829100ce0be40f282c7003e02540558089083e010c13580a907fe023401284e68007004403d8e350292) (ReplayFast.packedGroup 3 0x1e00b800d177e001c0168bba800f00145df801d000200345e08bbd0e2a057c5dd84bf0066211400780cb004200142938161001a057c008849b08d207fc0038bbb004e032a007cbbd178200ec0074021859a097a007c001001a2efc00781ee803b2efc7e58bbb000a00740108031177a11c438a8fbb00820704011841d006a00145de8715178212fc00140359e8e00145e084bf1e1e2ee473980011c6a00347ac8f7b00260c7c6af8393044e00d41548a191df61d7c2cb852d0a8216dc01b823f0f76171402486b90cf222cc33e806102e500d600686e30069010600a8bba806300340168bba802300440188bba805f)) (q (ReplayFast.packedGroup 2 0x2f0438a80031eb22eec00a84bf007e00940048bb91e1e3eec00c801b063e3dec6af8393044e2efc01c801f0056004c01987b900e608d40148e730d8221346ba8173055237ec0e18efb02960f9433e8f47133a120c02a82630016028c7b5805f1eba08e416c85c5005d000e0028bc10e2a2efc5dd84bf0005) (ReplayFast.packedGroup 0 0xbb700022ef401f8bba800300140038017007a39240008e35001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008000000088040000000000000000040049020000420200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008000000088040000000000000000040049020000420200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008000000088040000000000000000040049020000420200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 58, 77, 84, 87, 90, 102, 174, 183, 187, 219, 234] 0x40008000000088040000000000000000040049020000420200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j11.mp hpred)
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
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
