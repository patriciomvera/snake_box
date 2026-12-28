import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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

def near (s : List Nat) (x : Nat) := s.any fun y => adjacent y x

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.union (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) :
    w.countP (near s) ≤ 2*s.length := by
  induction s with
  | nil => simp [near]
  | cons y s ih =>
    have add (l : List Nat) : l.countP (near (y::s)) ≤ l.countP (adjacent y) + l.countP (near s) := by
      induction l with
      | nil => simp
      | cons x l il =>
        simp only [List.countP_cons,show near (y::s) x = (adjacent y x || near s x) by simp [near]]
        cases adjacent y x <;> cases near s x <;> simp <;> omega
    have := add w
    have u := ih (fun x hx => sub (by simp [hx]))
    have v := h.degree y (sub (by simp))
    rw [List.length_cons]
    omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.cut (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d)
    (b : Bool) (mono : ∀ y ∈ s, odd6 y = b) :
    cube.countP (near s) ≤ 2*s.length + cap k := by
  have a := h.split (near s)
  have c := (h.capacity.2 (!b)).2
  have u := h.union s sub
  have m : (emptyCols w).countP (near s) ≤ (emptyCols w).countP (shade (!b)) := by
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
    exact List.mem_filter.mpr ⟨hx,by cases b <;> cases z : odd6 x <;> simp [shade,z] at *⟩
  omega


theorem Sheet.extra {p : Path} {k : Nat} {w d : List Nat} (h : Sheet p k w d) (ps : List Nat) (hlt : ps.length < k) :
    ∃ x ∈ d, x ∉ ps := by
  apply Classical.byContradiction; intro no
  have sub : d ⊆ ps := fun x hx => Classical.byContradiction fun nx => no ⟨x, hx, nx⟩
  have hle := List.Nodup.length_le_of_subset h.distinct sub
  rw [h.size] at hle
  omega

end Wedge

namespace Wedge
theorem recover (x : Nat) (hx : x < 64) : ∃ u : Word 6, pack u = x := by
  have all : ∀ y : Fin 64, pack (fun i : Fin 6 => y.val.testBit i.val) = y.val := by decide
  exact ⟨_,all ⟨x,hx⟩⟩

def Port (p : Path) (u : Word 6) : Prop :=
  ∃ i j, (p i).1 ≠ (p j).1 ∧ (p i).2 = u ∧ (p j).2 = u
def Near (u v : Word 6) : Prop := u ≠ v ∧ ∃ x, wordAdj u x ∧ wordAdj v x
def Fork (p : Path) : Prop :=
  ∃ u v w, Port p u ∧ Port p v ∧ Port p w ∧ Near u v ∧ Near u w ∧ v ≠ w

theorem liftNear (u v : Word 6) (a b : Nat) (hu : pack u = a) (hv : pack v = b)
    (ab : a ≠ b) (pos : 0 < overlap a b) : Near u v := by
  refine ⟨fun e => ab (hu.symm.trans ((congrArg pack e).trans hv)), ?_⟩
  rw [overlap,List.countP_eq_length_filter] at pos
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos pos)
  obtain ⟨mem,ex⟩ := List.mem_filter.mp hx
  obtain ⟨z,ez⟩ := recover x (List.mem_range.mp mem)
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ex
  exact ⟨z,(adj_pack _ _).mp (by rw [hu,ez]; exact ha),
           (adj_pack _ _).mp (by rw [hv,ez]; exact hb)⟩

variable {p : Path} {k : Nat} {w d : List Nat}
theorem Sheet.port (h : Sheet p k w d) (a : Nat) (ha : a ∈ d) :
    ∃ u, Port p u ∧ pack u = a := by
  obtain ⟨i,j,_,u,v,neq⟩ := (h.ports a).mp ha
  exact ⟨(p i).2,⟨i,j,neq,rfl,pack_injective (v.trans u.symm)⟩,u⟩

theorem Near.symm {u v} (h : Near u v) : Near v u := by
  obtain ⟨ne,x,hx,hy⟩ := h
  exact ⟨ne.symm,x,hy,hx⟩


end Wedge
namespace Wedge

def jumps : List Bool → Nat
  | [] => 0
  | x :: xs => changes x xs

theorem skipRun (b : Bool) (n : Nat) (xs : List Bool) :
    changes b (List.replicate n b ++ xs) = changes b xs := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,changes,ih]

theorem stepRun (b t : Bool) (n : Nat) (xs : List Bool) :
    changes b (List.replicate (n+1) t ++ xs) =
    (if b = t then 0 else 1) + changes t xs := by
  rw [List.replicate_succ,List.cons_append,changes,skipRun]

theorem lastRun (b t : Bool) (n : Nat) :
    changes b (List.replicate (n+1) t) = (if b = t then 0 else 1) := by
  simpa only [List.append_nil,changes,Nat.add_zero] using stepRun b t n []

theorem jumpsRun (b : Bool) (n : Nat) (xs : List Bool) :
    jumps (List.replicate (n+1) b ++ xs) = changes b xs := by
  rw [List.replicate_succ,List.cons_append,jumps,skipRun]


end Wedge
namespace Wedge

def Carries (s : Fin 52 → Bool) (q : Fin 52 → Word 6) (n : Nat) :=
  ∃ i j, s i ≠ s j ∧ q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)

theorem Carries.port {s : Fin 52 → Bool} {q : Fin 52 → Word 6} {k n : Nat}
    {w d : List Nat} (h : Carries s q n) (lt : n < 64)
    (sh : Sheet (fun i => (s i,q i)) k w d) : n ∈ d := by
  obtain ⟨i,j,ne,u,v⟩ := h
  have tab : ∀ x : Fin 64, pack (fun h : Fin 6 => x.val.testBit h.val) = x.val := by decide
  have eq := tab ⟨n,lt⟩
  have a : pack (q i) = n := (congrArg pack u).trans eq
  have b : pack (q j) = n := (congrArg pack v).trans eq
  apply (sh.ports n).mpr
  rcases (sh.good.2 i j).mp (Or.inr ⟨ne,u.trans v.symm⟩) with e|e
  · exact ⟨i,j,e,a,b,ne⟩
  · exact ⟨j,i,e,b,a,Ne.symm ne⟩

set_option maxHeartbeats 3000000 in
theorem separate (s : Fin 52 → Bool) (q : Fin 52 → (Fin 6 → Bool))
    (rel : ∀ i j, ((s i=s j ∧ (∃ a, (q i) a ≠ (q j) a ∧ ∀ b, b ≠ a → (q i) b = (q j) b)) ∨ (s i ≠ s j ∧ q i=q j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val)
    (x y : (Fin 6 → Bool))
    (px : ∃ i j, s i ≠ s j ∧ q i=x ∧ q j=x)
    (py : ∃ i j, s i ≠ s j ∧ q i=y ∧ q j=y) : ¬ (∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j) := by
  intro e
  have both (z : (Fin 6 → Bool)) (h : ∃ i j, s i ≠ s j ∧ q i=z ∧ q j=z) (b : Bool) :
      ∃ i, s i=b ∧ q i=z := by
    obtain ⟨i,j,ne,a,c⟩ := h
    by_cases eq : s i=b
    · exact ⟨i,eq,a⟩
    exact ⟨j,by cases g : s i <;> cases f : s j <;> cases b <;> simp_all,c⟩
  obtain ⟨i,si,ix⟩ := both x px false
  obtain ⟨j,sj,jx⟩ := both x px true
  obtain ⟨l,sl,ly⟩ := both y py false
  obtain ⟨m,sm,my⟩ := both y py true
  have ij := (rel i j).mp (.inr ⟨by simp [si,sj],ix.trans jx.symm⟩)
  have lm := (rel l m).mp (.inr ⟨by simp [sl,sm],ly.trans my.symm⟩)
  have il := (rel i l).mp (.inl ⟨si.trans sl.symm,by rwa [ix,ly]⟩)
  have jm := (rel j m).mp (.inl ⟨sj.trans sm.symm,by rwa [jx,my]⟩)
  have im : i ≠ m := by rintro rfl; simp [si] at sm
  have jl : j ≠ l := by rintro rfl; simp [sj] at sl
  omega

variable {p : Path} {k : Nat} {w d : List Nat}
def bits (n : Nat) : Word 6 := fun i => n.testBit i.val
end Wedge

namespace Wedge.Fifth
open Wedge

section FixedS
variable {s : Fin 52 → Bool}

def NearWord (u v : Word 6) : Prop := u ≠ v ∧ ∃ x : Word 6, wordAdj u x ∧ wordAdj v x
def Tri (p : Path) : Prop :=
  ∃ u v w : Word 6, Port p u ∧ Port p v ∧ Port p w ∧ NearWord u v ∧ NearWord u w ∧ NearWord v w

def Banned (_ : Nat) (ps : List Nat) : Prop :=
  ∀ (q : Fin 52 → Word 6),
    Good (fun i => (s i, q i)) →
    ¬Tri (fun i => (s i, q i)) →
    (∀ x ∈ ps, x < 64 ∧ Carries s q x) → False

def Done (r xs : List Nat) : Prop := ∀ x ∈ xs, Banned (s := s) 5 (r ++ [x])

def nextSlots (ps : List Nat) : List Nat :=
  cube.filter (fun x => !ps.contains x && !near ps x)

def moveWord (q : Fin 6 → Fin 6) (c : Nat) (u : Word 6) : Word 6 :=
  fun i => bits c i != u (q i)

def pack6 (w : Word 6) : Nat :=
  (if w 0 then 1 else 0) + (if w 1 then 2 else 0) + (if w 2 then 4 else 0) +
  (if w 3 then 8 else 0) + (if w 4 then 16 else 0) + (if w 5 then 32 else 0)

theorem pack6_lt (w : Word 6) : pack6 w < 64 := by
  unfold pack6
  cases w 0 <;> cases w 1 <;> cases w 2 <;> cases w 3 <;> cases w 4 <;> cases w 5 <;> decide

theorem pack6_bit (w : Word 6) (k : Fin 6) : (pack6 w).testBit k.val = w k := by
  unfold pack6
  cases h0 : w 0 <;> cases h1 : w 1 <;> cases h2 : w 2 <;> cases h3 : w 3 <;> cases h4 : w 4 <;> cases h5 : w 5 <;> fin_cases k <;> simp [h0, h1, h2, h3, h4, h5]

def moveNat (q : Fin 6 → Fin 6) (c x : Nat) : Nat :=
  pack6 (moveWord q c (bits x))

structure Iso where
  q : Fin 6 → Fin 6
  c : Nat
  inj : Function.Injective q
  surj : Function.Surjective q

def move_iso (q : Fin 6 → Fin 6) (c : Nat)
    (hinj : Function.Injective q) (hsurj : Function.Surjective q) : Iso :=
  ⟨q, c, hinj, hsurj⟩

theorem moveWord_inj (g : Iso) : Function.Injective (moveWord g.q g.c) := by
  intro u v h
  funext j
  obtain ⟨i, rfl⟩ := g.surj j
  have hi := congrFun h i
  unfold moveWord at hi
  cases bits g.c i <;> cases u (g.q i) <;> cases v (g.q i) <;> simp_all

theorem moveWord_adj (g : Iso) {u v : Word 6} :
    wordAdj (moveWord g.q g.c u) (moveWord g.q g.c v) ↔ wordAdj u v := by
  constructor
  · rintro ⟨i, hi, rest⟩
    refine ⟨g.q i, ?_, ?_⟩
    · intro eq; apply hi; simp [moveWord, eq]
    · intro j hj
      obtain ⟨k, rfl⟩ := g.surj j
      have ki : k ≠ i := fun e => hj (congrArg g.q e)
      have hk := rest k ki
      unfold moveWord at hk
      cases bits g.c k <;> cases u (g.q k) <;> cases v (g.q k) <;> simp_all
  · rintro ⟨j, hj, rest⟩
    obtain ⟨i, rfl⟩ := g.surj j
    refine ⟨i, ?_, ?_⟩
    · intro eq; apply hj
      unfold moveWord at eq
      cases bits g.c i <;> cases u (g.q i) <;> cases v (g.q i) <;> simp_all
    · intro k ki
      simp [moveWord, rest (g.q k) (fun e => ki (g.inj e))]

theorem transfer {ps ts : List Nat} (g : Iso)
    (hmap : ts.all (fun y => ps.any (fun x => moveNat g.q g.c x == y)) = true)
    (hban : Banned (s := s) 5 ts) : Banned (s := s) 5 ps := by
  intro q good nt has
  let q' : Fin 52 → Word 6 := fun i => moveWord g.q g.c (q i)
  have good' : Good (fun i => (s i, q' i)) := by
    refine ⟨fun i j eq => good.1 (Prod.ext (congrArg Prod.fst eq)
      (moveWord_inj g (congrArg Prod.snd eq))), fun i j => ?_⟩
    rw [← good.2 i j]
    constructor <;> rintro (⟨hs, ha⟩ | ⟨hs, hq⟩)
    · exact Or.inl ⟨hs, (moveWord_adj g).mp ha⟩
    · exact Or.inr ⟨hs, moveWord_inj g hq⟩
    · exact Or.inl ⟨hs, (moveWord_adj g).mpr ha⟩
    · exact Or.inr ⟨hs, congrArg (moveWord g.q g.c) hq⟩
  have nt' : ¬Tri (fun i => (s i, q' i)) := by
    intro ⟨u, v, w, pu, pv, pw, huv, huw, hvw⟩
    have surjW : Function.Surjective (moveWord g.q g.c) := by
      intro z
      refine ⟨fun j => (let ⟨i, _⟩ := g.surj j; bits g.c i != z i), ?_⟩
      funext i
      unfold moveWord
      have hsub : (g.surj (g.q i)).choose = i := g.inj (g.surj (g.q i)).choose_spec
      simp only [hsub]
      cases bits g.c i <;> cases z i <;> rfl
    have liftP : ∀ z, Port (fun i => (s i, q' i)) (moveWord g.q g.c z) → Port (fun i => (s i, q i)) z := by
      rintro z ⟨i, j, hne, hi, hj⟩
      exact ⟨i, j, hne, moveWord_inj g hi, moveWord_inj g hj⟩
    have liftN : ∀ a b, NearWord (moveWord g.q g.c a) (moveWord g.q g.c b) → NearWord a b := by
      rintro a b ⟨hne, x, hax, hbx⟩
      obtain ⟨y, rfl⟩ := surjW x
      exact ⟨fun e => hne (congrArg (moveWord g.q g.c) e), y, (moveWord_adj g).mp hax, (moveWord_adj g).mp hbx⟩
    obtain ⟨a, rfl⟩ := surjW u
    obtain ⟨b, rfl⟩ := surjW v
    obtain ⟨c, rfl⟩ := surjW w
    exact nt ⟨a, b, c, liftP a pu, liftP b pv, liftP c pw, liftN a b huv, liftN a c huw, liftN b c hvw⟩
  apply hban q' good' nt'
  intro y hy
  have h1 := List.all_eq_true.mp hmap y hy
  obtain ⟨x, hx, hxy⟩ := List.any_eq_true.mp h1
  obtain ⟨_, i, j, hne, hi, hj⟩ := has x hx
  have yeq : moveNat g.q g.c x = y := beq_iff_eq.mp hxy
  have ylt : y < 64 := yeq ▸ pack6_lt _
  have heq : moveWord g.q g.c (bits x) = bits y := by
    funext k
    have := congrArg (fun n : Nat => n.testBit k.val) yeq
    simpa [moveNat, pack6_bit, bits] using this
  exact ⟨ylt, i, j, hne, by simp [q', hi, heq], by simp [q', hj, heq]⟩

variable (cnt : jumps (List.ofFn s) = 5)

theorem capacity {ps t : List Nat} (sub : t ⊆ ps) (b : Bool)
    (col : ∀ x ∈ t, odd6 x = b) (big : 2 * t.length + 9 < cube.countP (near t)) :
    Banned (s := s) 5 ps := by
  intro q good _ has
  obtain ⟨_, d, h⟩ := projection (fun i => (s i, q i)) good
  have eq : jumps (List.ofFn s) = changes (s 0) (tailSides (fun i => (s i, q i)) 0 51 rfl) := by
    rw [List.ofFn_succ, jumps]
    apply congrArg (changes (s 0))
    unfold tailSides
    apply congrArg List.ofFn
    funext i
    exact congrArg s (Fin.ext (by simp))
  rw [← eq, cnt] at h
  have subt : t ⊆ d := fun x hx =>
    let ⟨xlt, px⟩ := has x (sub hx)
    px.port xlt h
  have bound := h.cut t subt b col
  simp only [cap] at bound
  omega

theorem pickExtra {ps : List Nat} (hlen : ps.length = 4)
    (step : ∀ x ∈ nextSlots ps, x ∉ ([] : List Nat) → Banned (s := s) 5 (ps ++ [x])) :
    Banned (s := s) 5 ps := by
  intro q good nt has
  obtain ⟨_, d, h⟩ := projection (fun i => (s i, q i)) good
  have eq : jumps (List.ofFn s) = changes (s 0) (tailSides (fun i => (s i, q i)) 0 51 rfl) := by
    rw [List.ofFn_succ, jumps]
    apply congrArg (changes (s 0))
    unfold tailSides
    apply congrArg List.ofFn
    funext i
    exact congrArg s (Fin.ext (by simp))
  rw [← eq, cnt] at h
  have sub : ps ⊆ d := fun x hx => let ⟨xlt, px⟩ := has x hx; px.port xlt h
  obtain ⟨x, hx, hnx⟩ := h.extra ps (by omega)
  obtain ⟨z, pz, hz⟩ := h.port x hx
  have xlt : x < 64 := hz ▸ pack_lt z
  have ez : z = bits x := by
    funext i
    exact (pack_bit z i).symm.trans (congrArg (fun a : Nat => a.testBit i.val) hz)
  have px : Carries s q x := by rwa [ez] at pz
  have notAdj : near ps x = false := by
    apply Classical.byContradiction; intro bad
    obtain ⟨a, ha, ad⟩ := List.any_eq_true.mp (show near ps x = true from by
      cases t : near ps x <;> simp [t] at bad ⊢)
    obtain ⟨u, pu, hu⟩ := h.port a (sub ha)
    exact separate s q good.2 u z pu pz ((adj_pack _ _).mp (by rw [hu, hz]; exact ad))
  have memNext : x ∈ nextSlots ps := by
    unfold nextSlots
    rw [List.mem_filter]
    refine ⟨List.mem_range.mpr xlt, ?_⟩
    simp [List.contains_iff_mem, hnx, notAdj]
  exact step x memNext (by simp) q good nt (fun y hy => by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with hy | rfl
    · exact has y hy
    · exact ⟨xlt, px⟩)

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8192 in


theorem noTri {ps : List Nat} (a b c m : Nat)
    (ha : a ∈ ps) (hb : b ∈ ps) (hc : c ∈ ps)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (alt : a < 64) (blt : b < 64) (clt : c < 64) (mlt : m < 64)
    (am : adjacent a m = true) (bm : adjacent b m = true) (cm : adjacent c m = true) :
    Banned (s := s) 5 ps := by
  intro q _ nt has
  have packBits (n : Nat) (hn : n < 64) : pack (bits n) = n := by
    apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < 6
    · simpa [bits] using pack_bit (bits n) ⟨k, hk⟩
    · have h1 := Nat.testBit_lt_two_pow (lt_of_lt_of_le (pack_lt (bits n)) (Nat.pow_le_pow_right (by decide) (by omega)))
      have h2 := Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [h1, h2]
  have neW (x y : Nat) (hx : x < 64) (hy : y < 64) (hxy : x ≠ y) : bits x ≠ bits y := by
    intro e; apply hxy; rw [← packBits x hx, ← packBits y hy, e]
  have adjW (x : Nat) (hx : x < 64) (hxm : adjacent x m = true) : wordAdj (bits x) (bits m) :=
    (adj_pack (bits x) (bits m)).mp (by rw [packBits x hx, packBits m mlt]; exact hxm)
  exact nt ⟨bits a, bits b, bits c, (has a ha).2, (has b hb).2, (has c hc).2,
    ⟨neW a b alt blt hab, bits m, adjW a alt am, adjW b blt bm⟩,
    ⟨neW a c alt clt hac, bits m, adjW a alt am, adjW c clt cm⟩,
    ⟨neW b c blt clt hbc, bits m, adjW b blt bm, adjW c clt cm⟩⟩

theorem cover127 (cnt : jumps (List.ofFn s) = 5) (b1221 : Banned (s := s) 5 [0, 12, 48, 21]) (b1231 : Banned (s := s) 5 [0, 12, 48, 31]) (bold : Banned (s := s) 5 [0, 12, 48, 61]) (h : Done (s := s) [0, 12, 48, 7] [11, 19, 20]) : Banned (s := s) 5 [0, 12, 48, 7] := by
  apply pickExtra cnt (by decide)
  rw [show nextSlots [0, 12, 48, 7] = [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] by decide]
  intro x hx _
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact capacity cnt (t:=[12, 48, 9]) (by decide) false (by decide) (by decide)
  · exact capacity cnt (t:=[12, 48, 10]) (by decide) false (by decide) (by decide)
  · exact h 11 (by decide)
  · exact capacity cnt (t:=[12, 48, 17]) (by decide) false (by decide) (by decide)
  · exact capacity cnt (t:=[12, 48, 18]) (by decide) false (by decide) (by decide)
  · exact h 19 (by decide)
  · exact h 20 (by decide)
  · let q : Fin 6 → Fin 6 := fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | _ => 5
    apply transfer (move_iso q 0 (by intro a b; fin_cases a <;> fin_cases b <;> decide) (by intro b; fin_cases b <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩)) _ b1221
    decide
  · let q : Fin 6 → Fin 6 := fun i => match i.val with | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 3 | 4 => 4 | _ => 5
    apply transfer (move_iso q 0 (by intro a b; fin_cases a <;> fin_cases b <;> decide) (by intro b; fin_cases b <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩)) _ b1221
    decide
  · let q : Fin 6 → Fin 6 := fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 3 | _ => 5
    apply transfer (move_iso q 24 (by intro a b; fin_cases a <;> fin_cases b <;> decide) (by intro b; fin_cases b <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩)) _ b1231
    decide
  · let q : Fin 6 → Fin 6 := fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2 | 4 => 4 | _ => 5
    apply transfer (move_iso q 0 (by intro a b; fin_cases a <;> fin_cases b <;> decide) (by intro b; fin_cases b <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩)) _ b1221
    decide
  · let q : Fin 6 → Fin 6 := fun i => match i.val with | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 4 | _ => 5
    apply transfer (move_iso q 0 (by intro a b; fin_cases a <;> fin_cases b <;> decide) (by intro b; fin_cases b <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩)) _ b1221
    decide
  · exact capacity cnt (t:=[0, 12, 27]) (by decide) false (by decide) (by decide)
  · exact capacity cnt (t:=[0, 48, 29]) (by decide) false (by decide) (by decide)
  · exact capacity cnt (t:=[0, 48, 30]) (by decide) false (by decide) (by decide)
  · let q : Fin 6 → Fin 6 := fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | _ => 5
    apply transfer (move_iso q 0 (by intro a b; fin_cases a <;> fin_cases b <;> decide) (by intro b; fin_cases b <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩)) _ b1231
    decide
  · exact capacity cnt (t:=[12, 48, 33]) (by decide) false (by decide) (by decide)
  · exact capacity cnt (t:=[12, 48, 34]) (by decide) false (by decide) (by decide)
  · let q : Fin 6 → Fin 6 := fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 5 | _ => 4
    apply transfer (move_iso q 0 (by intro a b; fin_cases a <;> fin_cases b <;> decide) (by intro b; fin_cases b <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩)) _ (h 19 (by decide))
    decide
  · let q : Fin 6 → Fin 6 := fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 5 | _ => 4
    apply transfer (move_iso q 0 (by intro a b; fin_cases a <;> fin_cases b <;> decide) (by intro b; fin_cases b <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩)) _ (h 20 (by decide))
    decide
  · let q : Fin 6 → Fin 6 := fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 5 | _ => 4
    apply transfer (move_iso q 0 (by intro a b; fin_cases a <;> fin_cases b <;> decide) (by intro b; fin_cases b <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩)) _ b1221
    decide
  · let q : Fin 6 → Fin 6 := fun i => match i.val with | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 3 | 4 => 5 | _ => 4
    apply transfer (move_iso q 0 (by intro a b; fin_cases a <;> fin_cases b <;> decide) (by intro b; fin_cases b <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩)) _ b1221
    decide
  · let q : Fin 6 → Fin 6 := fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 5 | 4 => 3 | _ => 4
    apply transfer (move_iso q 24 (by intro a b; fin_cases a <;> fin_cases b <;> decide) (by intro b; fin_cases b <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩)) _ b1231
    decide
  · let q : Fin 6 → Fin 6 := fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2 | 4 => 5 | _ => 4
    apply transfer (move_iso q 0 (by intro a b; fin_cases a <;> fin_cases b <;> decide) (by intro b; fin_cases b <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩)) _ b1221
    decide
  · let q : Fin 6 → Fin 6 := fun i => match i.val with | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | _ => 4
    apply transfer (move_iso q 0 (by intro a b; fin_cases a <;> fin_cases b <;> decide) (by intro b; fin_cases b <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩)) _ b1221
    decide
  · exact capacity cnt (t:=[0, 12, 43]) (by decide) false (by decide) (by decide)
  · exact capacity cnt (t:=[0, 48, 45]) (by decide) false (by decide) (by decide)
  · exact capacity cnt (t:=[0, 48, 46]) (by decide) false (by decide) (by decide)
  · let q : Fin 6 → Fin 6 := fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 5 | _ => 4
    apply transfer (move_iso q 0 (by intro a b; fin_cases a <;> fin_cases b <;> decide) (by intro b; fin_cases b <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩)) _ b1231
    decide
  · exact capacity cnt (t:=[0, 12, 51]) (by decide) false (by decide) (by decide)
  · exact capacity cnt (t:=[0, 12, 53]) (by decide) false (by decide) (by decide)
  · exact capacity cnt (t:=[0, 12, 54]) (by decide) false (by decide) (by decide)
  · let q : Fin 6 → Fin 6 := fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 4 | 3 => 5 | 4 => 2 | _ => 3
    apply transfer (move_iso q 0 (by intro a b; fin_cases a <;> fin_cases b <;> decide) (by intro b; fin_cases b <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩)) _ b1231
    decide
  · exact capacity cnt (t:=[0, 12, 57]) (by decide) false (by decide) (by decide)
  · exact capacity cnt (t:=[0, 12, 58]) (by decide) false (by decide) (by decide)
  · let q : Fin 6 → Fin 6 := fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 4 | 3 => 5 | 4 => 3 | _ => 2
    apply transfer (move_iso q 0 (by intro a b; fin_cases a <;> fin_cases b <;> decide) (by intro b; fin_cases b <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩)) _ b1231
    decide
  · let q : Fin 6 → Fin 6 := fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 4 | 3 => 5 | 4 => 2 | _ => 3
    apply transfer (move_iso q 12 (by intro a b; fin_cases a <;> fin_cases b <;> decide) (by intro b; fin_cases b <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩)) _ b1231
    decide
  · let q : Fin 6 → Fin 6 := fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | _ => 5
    apply transfer (move_iso q 0 (by intro a b; fin_cases a <;> fin_cases b <;> decide) (by intro b; fin_cases b <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩)) _ bold
    decide
  · let q : Fin 6 → Fin 6 := fun i => match i.val with | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 3 | 4 => 4 | _ => 5
    apply transfer (move_iso q 0 (by intro a b; fin_cases a <;> fin_cases b <;> decide) (by intro b; fin_cases b <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩)) _ bold
    decide
  · exact capacity cnt (t:=[0, 12, 63]) (by decide) false (by decide) (by decide)

end FixedS
end Wedge.Fifth

open Wedge Wedge.Fifth in
set_option maxHeartbeats 80000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro s q inj adj a b c d e f sum b2 c2 d2 e2 shape _ _ nt _ p0 p12 p48 p7
  by_contra hno
  have good : Good (fun i => (s i, q i)) :=
    ⟨fun i j eq => inj i j (congrArg Prod.fst eq) (congrArg Prod.snd eq), adj⟩
  have ntri : ¬Tri (fun i => (s i, q i)) := nt
  have cnt : jumps (List.ofFn s) = 5 := by
    rw [shape]
    simp only [List.append_assoc, jumpsRun, stepRun, lastRun]
    decide
  have b21 : Banned (s := s) 5 [0, 12, 48, 21] := fun q' g' nt' has' =>
    hno ⟨q', fun i j hs hq => g'.1 (Prod.ext hs hq), g'.2, nt', Or.inl (fun x hx => (has' x hx).2)⟩
  have b31 : Banned (s := s) 5 [0, 12, 48, 31] := fun q' g' nt' has' =>
    hno ⟨q', fun i j hs hq => g'.1 (Prod.ext hs hq), g'.2, nt', Or.inr (Or.inl (fun x hx => (has' x hx).2))⟩
  have b61 : Banned (s := s) 5 [0, 12, 48, 61] := fun q' g' nt' has' =>
    hno ⟨q', fun i j hs hq => g'.1 (Prod.ext hs hq), g'.2, nt', Or.inr (Or.inr (Or.inl (fun x hx => (has' x hx).2)))⟩
  have d7 : Done (s := s) [0, 12, 48, 7] [11, 19, 20] := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact fun q' g' nt' has' => hno ⟨q', fun i j hs hq => g'.1 (Prod.ext hs hq), g'.2, nt', Or.inr (Or.inr (Or.inr ⟨11, by decide, fun x hx => (has' x (by simp at hx ⊢; tauto)).2⟩))⟩
    · exact fun q' g' nt' has' => hno ⟨q', fun i j hs hq => g'.1 (Prod.ext hs hq), g'.2, nt', Or.inr (Or.inr (Or.inr ⟨19, by decide, fun x hx => (has' x (by simp at hx ⊢; tauto)).2⟩))⟩
    · exact noTri 0 12 20 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have b7 : Banned (s := s) 5 [0, 12, 48, 7] := cover127 cnt b21 b31 b61 d7
  exact b7 q good ntri (fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact ⟨by decide, ‹_›⟩)
