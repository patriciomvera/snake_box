import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib
namespace Q7.Orbit123444
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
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
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridge (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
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

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end Cert123444
namespace Q7.Orbit123444
open Cert123444
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad (walk t p) x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.forest,?_,?_⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : (walk t p).contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly (walk t p) x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad (walk t p)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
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
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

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

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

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

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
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

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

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
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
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

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s2307197 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 9298240007367613317292) (lf 286727) (lf 286727)) (node (lf 15235080355) (lf 16107233392) (lf 15235080355) (lf 15235080355)) (lf 855787295844221082) (lf 132505178595533)) (node (node (lf 1433745) (lf 2023651) (lf 1433745) (lf 1433745)) (node (lf 10994520702001000833058) (lf 105565599039546) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 140200686117023) (lf 5973385241)) (node (node (lf 100615985488019) (lf 3244303) (lf 100615985488019) (lf 100615985488019)) (lf 35737416622121) (lf 55530505183301) (lf 1859683)) (node (node (lf 4093911069) (lf 3244369) (lf 4093911069) (lf 4093911069)) (lf 105015777091763) (lf 12175256455500821782594) (lf 61030211084331))) (node (node (node (lf 1220741) (lf 8523735119) (lf 1220741) (lf 1220741)) (node (lf 125905692565667) (lf 13422960712) (lf 125905692565667) (lf 125905692565667)) (lf 8389140541) (lf 6107586627)) (node (node (lf 1450129) (lf 8389492796) (lf 1450129) (lf 1450129)) (node (lf 1053944578930204834) (lf 139650862661696) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 35738356260897) (lf 414381199000682522)) (node (node (lf 3246879176145877778440) (lf 3178785) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 132504104607919) (lf 125908377247941) (lf 1876069)) (node (node (lf 6375612447) (lf 3162479) (lf 6375612447) (lf 6375612447)) (lf 3825655849) (lf 5436448843) (lf 129207851638955))) (node (node (node (lf 9740205152083120300038) (lf 62129856946257) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 96218610196643) (lf 100065759117336) (lf 96218610196643) (lf 96218610196643)) (lf 1135011022429847708) (lf 396363501956268052)) (node (node (lf 12013723795) (lf 69826371108926) (lf 12013723795) (lf 12013723795)) (node (lf 15906218155) (lf 131956025983066) (lf 15906218155) (lf 15906218155)) (lf 869299194305118384) (lf 68725718556749)) (node (node (lf 6789122479188201341064) (lf 3244331) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3691405331) (lf 113263121064070) (lf 134705812644037)) (node (node (lf 14966841503) (lf 14228168788) (lf 14966841503) (lf 14966841503)) (lf 4362543129) (lf 15906480325) (lf 68727060930661))) (node (node (node (lf 1417349) (lf 132507057660081) (lf 1417349) (lf 1417349)) (node (lf 128104447402149) (lf 119858042454056) (lf 128104447402149) (lf 128104447402149)) (lf 69823216705567) (lf 5570617367)) (node (node (lf 117108525670547) (lf 3260675) (lf 117108525670547) (lf 117108525670547)) (lf 4228243495) (lf 13356277955) (lf 14967070879)) (node (node (lf 102815008792731) (lf 3309887) (lf 102815008792731) (lf 102815008792731)) (lf 4093943829) (lf 128107668906181) (lf 7382777926)) (node (node (lf 7084274890716363292816) (lf 12214919222) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 279256166205636650) (lf 13893198023) (lf 130307900350669)))) (node (node (node (node (lf 1161964990027153414) (lf 62129856929871) (lf 1161964990027153414) (lf 1161964990027153414)) (node (lf 1351717) (lf 17046757502) (lf 1351717) (lf 1351717)) (lf 1548349) (lf 132505178579145)) (node (node (lf 1695879) (lf 1859763) (lf 1695879) (lf 1695879)) (node (lf 102816082665643) (lf 125356808634426) (lf 102816082665643) (lf 102816082665643)) (lf 140200551866543) (lf 119311307448473)) (node (node (lf 819742003734659206) (lf 3178773) (lf 819742003734659206) (lf 819742003734659206)) (lf 62125695672361) (lf 11953940561512800755778) (lf 6778806307)) (node (node (lf 6241624093) (lf 3195229) (lf 6241624093) (lf 6241624093)) (lf 105015642841239) (lf 120410416455883) (lf 495455339820105770))) (node (node (node (lf 73735) (lf 132507192090831) (lf 73735) (lf 73735)) (node (lf 1026915284114751620) (lf 14630920282) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 8389107741) (lf 14295916691)) (node (node (lf 1812111379) (lf 139104664527037) (lf 1812111379) (lf 1812111379)) (node (lf 3020251173) (lf 128656283091016) (lf 3020251173) (lf 3020251173)) (lf 292768064666468384) (lf 122610245001371)) (node (node (lf 101715094462613) (lf 3326241) (lf 101715094462613) (lf 101715094462613)) (lf 132504104607913) (lf 8412670172895966150788) (lf 59930162274341)) (node (node (lf 4228112407) (lf 3187075) (lf 4228112407) (lf 4228112407)) (lf 35737953558553) (lf 5436448837) (lf 1062978719843958954))) (node (node (node (lf 7379454313395251101828) (lf 62129789829168) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 783718705347707014) (lf 116558433779736) (lf 783718705347707014) (lf 783718705347707014)) (lf 35738356244527) (lf 134704738771141)) (node (node (lf 1220629) (lf 140204310257855) (lf 1220629) (lf 1220629)) (node (lf 12684992677) (lf 131956697071716) (lf 12684992677) (lf 12684992677)) (lf 869298094524989600) (lf 12839492372788972978204)) (node (node (lf 7969822190145161576584) (lf 3178801) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12282388643) (lf 40136939708425) (lf 130307497435301)) (node (node (lf 35736342732825) (lf 16107217008) (lf 35736342732825) (lf 35736342732825)) (lf 101717107875993) (lf 6376005711) (lf 68727060930605))) (node (node (node (lf 1679533) (lf 8892402629997261095088) (lf 1679533) (lf 1679533)) (node (lf 128105521160357) (lf 138549740404776) (lf 128105521160357) (lf 128105521160357)) (lf 96114251527134608856891422) (lf 48384015122454)) (node (node (lf 1237015) (lf 3178761) (lf 1237015) (lf 1237015)) (lf 11879702699) (lf 13624729795) (lf 140202699612319)) (node (node (lf 120409073885339) (lf 3195205) (lf 120409073885339) (lf 120409073885339)) (lf 32988704571412) (lf 128107132035209) (lf 7382548518)) (node (node (lf 3422855203) (lf 12886007872) (lf 3422855203) (lf 3422855203)) (lf 279255615845777434) (lf 16040714439) (lf 139104396091621)))) (node (node (node (node (lf 1204359) (lf 7584210991) (lf 1204359) (lf 1204359)) (node (lf 6778298403) (lf 11275477032) (lf 6778298403) (lf 6778298403)) (lf 68723839311931) (lf 1728595)) (node (node (lf 927837191354318982) (lf 16980549845) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167038635) (lf 139650460008506) (lf 129205167038635) (lf 129205167038635)) (lf 7084410014100092207262) (lf 52233044189267)) (node (node (lf 31337759301653) (lf 3162391) (lf 31337759301653) (lf 31337759301653)) (lf 91882494582086001678942224) (lf 117111478853827) (lf 7181459523)) (node (node (lf 10805813397) (lf 3162463) (lf 10805813397) (lf 10805813397)) (lf 7010591510958326464662) (lf 129207314784459) (lf 131407546245323))) (node (node (node (lf 1122439) (lf 140203773485263) (lf 1122439) (lf 1122439)) (node (lf 2751782947) (lf 15704662122) (lf 2751782947) (lf 2751782947)) (lf 139101174472891) (lf 1744981)) (node (node (lf 3422740499) (lf 16980476092) (lf 3422740499) (lf 3422740499)) (node (lf 4094042157) (lf 119860995244116) (lf 4094042157) (lf 4094042157)) (lf 106115691421857) (lf 122060489179290)) (node (node (lf 101715094462601) (lf 3309861) (lf 101715094462601) (lf 101715094462601)) (lf 8855301943827497287824) (lf 4899528771) (lf 486444291670442020)) (node (node (lf 10805829783) (lf 1089553) (lf 10805829783) (lf 10805829783)) (lf 4362543145) (lf 7315497029) (lf 68727060930667))) (node (node (node (lf 368669) (lf 132507192107241) (lf 368669) (lf 368669)) (node (lf 1384489) (lf 131951596797976) (lf 1384489) (lf 1384489)) (lf 35738356211743) (lf 1098997070630109332)) (node (node (lf 5704425491) (lf 140204243140798) (lf 5704425491) (lf 5704425491)) (node (lf 1433647) (lf 138554169589866) (lf 1433647) (lf 1433647)) (lf 5570601027) (lf 6376087583)) (node (node (lf 50031738724379) (lf 3326257) (lf 50031738724379) (lf 50031738724379)) (lf 837769598262853778) (lf 360328107062231048) (lf 8707908163813707907236)) (node (node (lf 10805829789) (lf 1187847) (lf 10805829789) (lf 10805829789)) (lf 101717040758936) (lf 7449731147) (lf 110016382146554406048989228))) (node (node (node (lf 647185) (lf 811091) (lf 647185) (lf 647185)) (node (lf 8560081976655523119240) (lf 109963377180726) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691405495) (lf 5973385289)) (node (node (lf 30238650343447) (lf 3178765) (lf 30238650343447) (lf 30238650343447)) (lf 11745452199) (lf 8338874188302428700867) (lf 14966988961)) (node (node (lf 120409073868947) (lf 3342661) (lf 120409073868947) (lf 120409073868947)) (lf 34638307680279) (lf 8560262138234951729288) (lf 128108474212521)) (node (node (lf 6644097059) (lf 14228185172) (lf 6644097059) (lf 6644097059)) (lf 103916399648939) (lf 44535523156041) (lf 139104396091565)))) (node (node (node (node (lf 1597587) (lf 7449960527) (lf 1597587) (lf 1597587)) (node (lf 6778363941) (lf 12483436602) (lf 6778363941) (lf 6778363941)) (lf 68723570860077) (lf 5704933395)) (node (node (lf 401425) (lf 17047675062) (lf 401425) (lf 401425)) (node (lf 129205167022243) (lf 125357211287616) (lf 129205167022243) (lf 129205167022243)) (lf 9371810785588483047582) (lf 52232909905947)) (node (node (lf 18143619751945) (lf 3162395) (lf 18143619751945) (lf 18143619751945)) (lf 106114751783085) (lf 125908377182403) (lf 15369789603)) (node (node (lf 1302559) (lf 3195245) (lf 1302559) (lf 1302559)) (lf 9076653869361651826838) (lf 129207314768067) (lf 130307900137643))) (node (node (node (lf 1122313) (lf 1080995317913600174) (lf 1122313) (lf 1122313)) (node (lf 3154436131) (lf 16912621692) (lf 3154436131) (lf 3154436131)) (lf 139101174472861) (lf 51133264076821)) (node (node (lf 10134659219) (lf 69826438225983) (lf 10134659219) (lf 10134659219)) (node (lf 7315365933) (lf 138552693194836) (lf 7315365933) (lf 7315365933)) (lf 106115557171361) (lf 68725718605909)) (node (node (lf 119307817394325) (lf 3309863) (lf 119307817394325) (lf 119307817394325)) (lf 417827) (lf 581699) (lf 130307497681093)) (node (node (lf 12819095707) (lf 12214902838) (lf 12819095707) (lf 12819095707)) (lf 466985) (lf 13758980293) (lf 59930565189709))) (node (node (node (lf 1286289) (lf 132507192074417) (lf 1286289) (lf 1286289)) (node (lf 252227970163589156) (lf 102265856147496) (lf 252227970163589156) (lf 252227970163589156)) (lf 34638576148527) (lf 5973368855)) (node (node (lf 5704491029) (lf 3187075) (lf 5704491029) (lf 5704491029)) (node (lf 7449485359) (lf 139654889193596) (lf 7449485359) (lf 7449485359)) (lf 6644359235) (lf 8523603999)) (node (node (lf 50031738707987) (lf 3162431) (lf 50031738707987) (lf 50031738707987)) (lf 4094058533) (lf 128106595147973) (lf 7449894983)) (node (node (lf 106113677893785) (lf 10201653272) (lf 106113677893785) (lf 106113677893785)) (lf 34638710399003) (lf 14027448523) (lf 139104396091627))) (node (node (node (lf 647199) (lf 2023669) (lf 647199) (lf 647199)) (node (lf 1400875) (lf 128655075131446) (lf 1400875) (lf 1400875)) (lf 106115691372719) (lf 5973286937)) (node (node (lf 3691241495) (lf 3293453) (lf 3691241495) (lf 3691241495)) (lf 16040452263) (lf 46734412128323) (lf 14899937440)) (node (node (lf 1946378261) (lf 3293515) (lf 1946378261) (lf 1946378261)) (lf 279253966913945622) (lf 50033081294923) (lf 128108407095464)) (node (node (lf 11476967587) (lf 15301927012) (lf 11476967587) (lf 11476967587)) (lf 105015911276699) (lf 12396576851988690042896) (lf 9298240007368016167084))))) (node (node (node (node (node (lf 286739) (lf 1957999) (lf 286739) (lf 286739)) (node (lf 12013887651) (lf 16912449543) (lf 12013887651) (lf 12013887651)) (lf 855787295844155546) (lf 14027448521)) (node (node (lf 1695889) (lf 2023635) (lf 1695889) (lf 1695889)) (node (lf 10994736874783114616866) (lf 109963645616186) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 105015911309487) (lf 5973286937)) (node (node (lf 711652314142883974) (lf 3260687) (lf 711652314142883974) (lf 711652314142883974)) (lf 62125695688745) (lf 55531042054213) (lf 827491)) (node (node (lf 6241394717) (lf 3293521) (lf 6241394717) (lf 6241394717)) (lf 101717107957927) (lf 12175328513094859710530) (lf 59930565173323))) (node (node (node (lf 1351813) (lf 8523735087) (lf 1351813) (lf 1351813)) (node (lf 125905692598437) (lf 14227767313) (lf 125905692598437) (lf 125905692598437)) (lf 68723839311917) (lf 6107586579)) (node (node (lf 1712273) (lf 8389361724) (lf 1712273) (lf 1712273)) (node (lf 1053944579064422562) (lf 116561655005256) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 35738356162593) (lf 423388398255423514)) (node (node (lf 3246879176145877762056) (lf 3211553) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 106114751766697) (lf 7822338331541218279556) (lf 59930162520133)) (node (node (lf 2080595991) (lf 3285391) (lf 2080595991) (lf 2080595991)) (lf 3825655833) (lf 5167996997) (lf 1071986469458690250))) (node (node (node (lf 110512261243017) (lf 62129856946225) (lf 110512261243017) (lf 110512261243017)) (node (lf 100616656707747) (lf 102264782405656) (lf 100616656707747) (lf 100616656707747)) (lf 1135012671898615964) (lf 414377900465750036)) (node (node (lf 14161207443) (lf 69826371108926) (lf 14161207443) (lf 14161207443)) (node (lf 11879686309) (lf 138553095848026) (lf 11879686309) (lf 11879686309)) (lf 869299194305118368) (lf 68725718556701)) (node (node (lf 7969714099905612644488) (lf 3260715) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3959840803) (lf 113263053914246) (lf 134705812644005)) (node (node (lf 8191210140627843104918) (lf 14630821978) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 3825541145) (lf 1062963875027697860) (lf 62129722662989))) (node (node (node (lf 1679493) (lf 132506789224625) (lf 1679493) (lf 1679493)) (node (lf 128104984289447) (lf 125355600674856) (lf 128104984289447) (lf 128104984289447)) (lf 69823216672815) (lf 6375923735)) (node (node (lf 117108525703317) (lf 3293443) (lf 117108525703317) (lf 117108525703317)) (lf 7449468967) (lf 13624713411) (lf 17114587343)) (node (node (lf 120407194837147) (lf 3326271) (lf 120407194837147) (lf 120407194837147)) (lf 32989107339300) (lf 128106595131529) (lf 7382777894)) (node (node (lf 1335331) (lf 12482723847) (lf 1335331) (lf 1335331)) (lf 279256166205636634) (lf 14966972619) (lf 130307900350637)))) (node (node (node (node (lf 1204357) (lf 62129856929839) (lf 1204357) (lf 1204357)) (node (lf 2751766563) (lf 10200743953) (lf 2751766563) (lf 2751766563)) (lf 4362575931) (lf 16174948557)) (node (node (lf 1433759) (lf 1728691) (lf 1433759) (lf 1433759)) (node (lf 129204361732267) (lf 128655343566906) (lf 129204361732267) (lf 129204361732267)) (lf 140200551866527) (lf 14564270233)) (node (node (lf 1253401) (lf 3195157) (lf 1253401) (lf 1253401)) (lf 62126769446957) (lf 11953940565910847266882) (lf 876643)) (node (node (lf 10805813403) (lf 3244381) (lf 10805813403) (lf 10805813403)) (lf 105015642742935) (lf 129206509478091) (lf 495455339819909162))) (node (node (node (lf 188423) (lf 132507192090799) (lf 188423) (lf 188423)) (node (lf 1026915284316102788) (lf 15301640209) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 95509714830349899919622172) (lf 14698569923)) (node (node (lf 3422724115) (lf 16980541676) (lf 3422724115) (lf 3422724115)) (node (lf 4094009387) (lf 131954818023496) (lf 4094009387) (lf 4094009387)) (lf 292768064398032928) (lf 120410684874907)) (node (node (lf 119307280507029) (lf 3178789) (lf 119307280507029) (lf 119307280507029)) (lf 7084346957107568115856) (lf 8412670172896167501956) (lf 59380406698052)) (node (node (lf 6375596055) (lf 3219847) (lf 6375596055) (lf 6375596055)) (lf 4362543159) (lf 6241787981) (lf 1071985919098699946))) (node (node (node (lf 237585) (lf 508967238280806448) (lf 237585) (lf 237585)) (node (lf 819747502366670982) (lf 119856968712216) (lf 819747502366670982) (lf 819747502366670982)) (lf 35738356244511) (lf 119311307415701)) (node (node (lf 1677893651) (lf 140203773386943) (lf 1677893651) (lf 1677893651)) (node (lf 15906218149) (lf 138553766936676) (lf 15906218149) (lf 15906218149)) (lf 1597507) (lf 1826911)) (node (node (lf 7969822190145161560200) (lf 3211569) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12282388627) (lf 48933703852103) (lf 134705543946405)) (node (node (lf 10625473221738958618640) (lf 16912523388) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 106115288604825) (lf 7449747535) (lf 68726792429645))) (node (node (node (lf 918828892453732484) (lf 1085498367919390896) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128105521225897) (lf 139649252048936) (lf 128105521225897) (lf 128105521225897)) (lf 96114251527134608856825886) (lf 51682952658966)) (node (node (lf 17044108140563) (lf 3211529) (lf 17044108140563) (lf 17044108140563)) (lf 11879702695) (lf 14161600707) (lf 1144036915530023070)) (node (node (lf 102815008776339) (lf 3227973) (lf 102815008776339) (lf 102815008776339)) (lf 32989107224596) (lf 8560262142083443769540) (lf 60479716769830)) (node (node (lf 6644080675) (lf 13422362631) (lf 6644080675) (lf 6644080675)) (lf 105016045559987) (lf 16040845519) (lf 132507057823949)))) (node (node (node (node (lf 1335431) (lf 69826572574799) (lf 1335431) (lf 1335431)) (node (lf 3020234789) (lf 12214255633) (lf 3020234789) (lf 3020234789)) (lf 4094124077) (lf 696403)) (node (node (lf 1187857) (lf 16443547861) (lf 1187857) (lf 1187857)) (node (lf 102816082649251) (lf 109964048269376) (lf 102816082649251) (lf 102816082649251)) (lf 9371810785588751548590) (lf 52233044189211)) (node (node (lf 18143619768329) (lf 3211543) (lf 18143619768329) (lf 18143619768329)) (lf 91882494649641645491191824) (lf 125907571876035) (lf 7181459491)) (node (node (lf 12684894365) (lf 3318163) (lf 12684894365) (lf 12684894365)) (lf 9076653869361651925158) (lf 120410416439491) (lf 131407546245291))) (node (node (node (lf 1237127) (lf 140203773485231) (lf 1237127) (lf 1237127)) (node (lf 3154452519) (lf 16107044881) (lf 3154452519) (lf 3154452519)) (lf 139100906021037) (lf 51132995625029)) (node (node (lf 5570224147) (lf 139104597409980) (lf 5570224147) (lf 5570224147)) (node (lf 7315267629) (lf 125358553464916) (lf 7315267629) (lf 7315267629)) (lf 106115691389089) (lf 120410617757850)) (node (node (lf 119309428007063) (lf 3162407) (lf 119309428007063) (lf 119309428007063)) (lf 1466419) (lf 5302198343) (lf 59380406452260)) (node (node (lf 12819112095) (lf 1187973) (lf 12819112095) (lf 12819112095)) (lf 4362543129) (lf 7315628109) (lf 62129722712141))) (node (node (node (lf 630813) (lf 132507192107217) (lf 630813) (lf 630813)) (node (lf 26940786663461) (lf 138548666662936) (lf 26940786663461) (lf 26940786663461)) (lf 69823350956087) (lf 9002984002601856041108)) (node (node (lf 1946361877) (lf 140203706269886) (lf 1946361877) (lf 1946361877)) (node (lf 3288719403) (lf 139653681234026) (lf 3288719403) (lf 3288719403)) (lf 6644342851) (lf 69825364451407)) (node (node (lf 32437673615379) (lf 3178813) (lf 32437673615379) (lf 32437673615379)) (lf 4094107699) (lf 396356904081195016) (lf 9003056068993060733092)) (node (node (lf 106113677910169) (lf 1105937) (lf 106113677910169) (lf 106113677910169)) (lf 105565532782744) (lf 6375989319) (lf 110016824881924623630434348))) (node (node (node (lf 253959) (lf 811059) (lf 253959) (lf 253959)) (node (lf 8560118005452542083208) (lf 116560447045686) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115691405487) (lf 729173)) (node (node (lf 2080579607) (lf 3195149) (lf 2080579607) (lf 2080579607)) (lf 12819226795) (lf 1613893) (lf 14564335777)) (node (node (lf 837756402579759250) (lf 3162443) (lf 837756402579759250) (lf 837756402579759250)) (lf 30239992635415) (lf 8560262142083443769480) (lf 132506789159081)) (node (node (lf 6644129827) (lf 14630469639) (lf 6644129827) (lf 6644129827)) (lf 103916399648923) (lf 62127843434573) (lf 139104127590605)))) (node (node (node (node (lf 1597603) (lf 7449960495) (lf 1597603) (lf 1597603)) (node (lf 10773348923201055662114) (lf 12885426193) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 68723570860061) (lf 745555)) (node (node (lf 663569) (lf 2072701) (lf 663569) (lf 663569)) (node (lf 837765199746654370) (lf 128655746220096) (lf 837765199746654370) (lf 837765199746654370)) (lf 9371806279240076607646) (lf 423388948615282762)) (node (node (lf 48930482233365) (lf 3195163) (lf 48930482233365) (lf 48930482233365)) (lf 132503030849709) (lf 117111747322053) (lf 15772442819)) (node (node (lf 2214846491) (lf 3244397) (lf 2214846491) (lf 2214846491)) (lf 9076653868811560468630) (lf 981897982156300482) (lf 131407411962059))) (node (node (node (lf 40134926082057) (lf 1144046262788145326) (lf 40134926082057) (lf 40134926082057)) (node (lf 3691307043) (lf 17046683665) (lf 3691307043) (lf 3691307043)) (lf 864795044787617948) (lf 51132995510293)) (node (node (lf 10403094675) (lf 8523726942) (lf 10403094675) (lf 10403094675)) (node (lf 11879686315) (lf 139652204838996) (lf 11879686315) (lf 11879686315)) (lf 106115557105825) (lf 51133398294557)) (node (node (lf 101715094446217) (lf 3326247) (lf 101715094446217) (lf 101715094446217)) (lf 417811) (lf 647239) (lf 134706081112293)) (node (node (lf 14966579355) (lf 12483338298) (lf 14966579355) (lf 14966579355)) (lf 466969) (lf 15906480331) (lf 59930565189677))) (node (node (node (lf 1417361) (lf 132507191877809) (lf 1417361) (lf 1417361)) (node (lf 252224121671548936) (lf 105564391079976) (lf 252224121671548936) (lf 252224121671548936)) (lf 34638576148511) (lf 5973270551)) (node (node (lf 10182981046451145187346) (lf 3195139) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 3154468903) (lf 5570650179) (lf 12913288357382577569822)) (node (node (lf 10404224882845128286226) (lf 3211583) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4094058517) (lf 128107668906183) (lf 7449894951)) (node (node (lf 10805813401) (lf 11274616839) (lf 10805813401) (lf 10805813401)) (lf 33539064487979) (lf 14027448519) (lf 132507057873101))) (node (node (node (lf 647215) (lf 2007267) (lf 647215) (lf 647215)) (node (lf 58827831877675) (lf 131953610063926) (lf 58827831877675) (lf 58827831877675)) (lf 106115691372703) (lf 729113)) (node (node (lf 84022336846697872777953286) (lf 3326221) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 16040583343) (lf 55530505150531) (lf 14899871904)) (node (node (lf 4093878299) (lf 3342667) (lf 4093878299) (lf 4093878299)) (lf 252231819058266134) (lf 58829979623499) (lf 131957033337000)) (node (node (lf 12013838499) (lf 15704342535) (lf 12013838499) (lf 12013838499)) (lf 105015911211163) (lf 12396716465226540220432) (lf 8855504637150434525356))))) (node (node (node (node (node (lf 548883) (lf 7584211051) (lf 548883) (lf 548883)) (node (lf 15235113123) (lf 16912539772) (lf 15235113123) (lf 15235113123)) (lf 846779546229620890) (lf 16174948559)) (node (node (lf 1302663) (lf 2023603) (lf 1302663) (lf 1302663)) (node (lf 10994736881380318609451) (lf 116560715481146) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 105015911309471) (lf 14564368585)) (node (node (lf 819738705199775878) (lf 3293455) (lf 819738705199775878) (lf 819738705199775878)) (lf 62126769446959) (lf 55531042086981) (lf 7181475939)) (node (node (lf 4093878293) (lf 3342673) (lf 4093878293) (lf 4093878293)) (lf 105015777091751) (lf 12175328519692063703115) (lf 59930565173291))) (node (node (node (lf 1613957) (lf 110621361578709332567638062) (lf 1613957) (lf 1613957)) (node (lf 774711505958748292) (lf 14228267092) (lf 774711505958748292) (lf 774711505958748292)) (lf 68723839311901) (lf 14698586323)) (node (node (lf 1204243) (lf 68726725247036) (lf 1204243) (lf 1204243)) (node (lf 1417261) (lf 119860189937736) (lf 1417261) (lf 1417261)) (lf 292768064666533936) (lf 122610245066955)) (node (node (lf 88520954929301) (lf 3244321) (lf 88520954929301) (lf 88520954929301)) (lf 132503030833321) (lf 8412634141899923931268) (lf 59930162520101)) (node (node (lf 4228112411) (lf 3309935) (lf 4228112411) (lf 4228112411)) (lf 466999) (lf 6241755211) (lf 1071986469458690218))) (node (node (node (lf 6198790635083801870468) (lf 62129856716849) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 100617059377319) (lf 105563317338136) (lf 100617059377319) (lf 100617059377319)) (lf 1564735) (lf 414379549934518292)) (node (node (lf 12013756563) (lf 140204310388959) (lf 12013756563) (lf 12013756563)) (node (lf 12685025453) (lf 139652607492186) (lf 12685025453) (lf 12685025453)) (lf 869299194305052832) (lf 12839352759550854397980)) (node (node (lf 7969822190145161576596) (lf 3309867) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3959840787) (lf 1646665) (lf 128108474179749)) (node (node (lf 1318945) (lf 15301910628) (lf 1318945) (lf 1318945)) (lf 106115288719529) (lf 1695823) (lf 62129722662957))) (node (node (node (lf 1417373) (lf 1085498367919587536) (lf 1417373) (lf 1417373)) (node (lf 128105521160359) (lf 128654135607336) (lf 128105521160359) (lf 128105521160359)) (lf 69823216672799) (lf 51682952757318)) (node (node (lf 702645114753925252) (lf 3326211) (lf 702645114753925252) (lf 702645114753925252)) (lf 7449600047) (lf 14161584323) (lf 17114587295)) (node (node (lf 102814874558611) (lf 3350935) (lf 102814874558611) (lf 102814874558611)) (lf 32989107339284) (lf 128107668971721) (lf 60479716769830)) (node (node (lf 2617548835) (lf 12483354682) (lf 2617548835) (lf 2617548835)) (lf 279256166205571098) (lf 16040714443) (lf 139104127639757)))) (node (node (node (node (lf 1335429) (lf 8523751535) (lf 1335429) (lf 1335429)) (node (lf 55528088969251) (lf 10201735192) (lf 55528088969251) (lf 55528088969251)) (lf 35738222026797) (lf 16174948553)) (node (node (lf 1695903) (lf 1108019663920054450) (lf 1695903) (lf 1695903)) (node (lf 102815948431523) (lf 131953878499386) (lf 102815948431523) (lf 102815948431523)) (lf 140200551833775) (lf 119311240331416)) (node (node (lf 18143619768341) (lf 3227925) (lf 18143619768341) (lf 18143619768341)) (lf 62126769446953) (lf 11953940565911115702338) (lf 811075)) (node (node (lf 10537361557) (lf 3277149) (lf 10537361557) (lf 10537361557)) (lf 135802505322663) (lf 120410282221763) (lf 486447590205374506))) (node (node (node (lf 319495) (lf 140203907735759) (lf 319495) (lf 319495)) (node (lf 1368103) (lf 15302008932) (lf 1368103) (lf 1368103)) (lf 106115557187757) (lf 14698569875)) (node (node (lf 5570207763) (lf 139104597409980) (lf 5570207763) (lf 5570207763)) (node (lf 7315234859) (lf 138551887888456) (lf 7315234859) (lf 7315234859)) (lf 292766964886405152) (lf 122060489244874)) (node (node (lf 101715631349911) (lf 3195173) (lf 101715631349911) (lf 101715631349911)) (lf 8855234388183685070992) (lf 1630279) (lf 59380406698020)) (node (node (lf 6375858207) (lf 1089543) (lf 6375858207) (lf 6375858207)) (lf 3825655849) (lf 7315529805) (lf 1941613))) (node (node (node (lf 368657) (lf 62129789599792) (lf 368657) (lf 368657)) (node (lf 819750800968704134) (lf 125354526933016) (lf 819750800968704134) (lf 819750800968704134)) (lf 69823350956091) (lf 1098997070630109380)) (node (node (lf 46730922074131) (lf 140204243271902) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906349229) (lf 139653278580836) (lf 15906349229) (lf 15906349229)) (lf 4765294659) (lf 6376087631)) (node (node (lf 1269787) (lf 3244337) (lf 1269787) (lf 1269787)) (lf 12550824099) (lf 44535120453641) (lf 9003074085041039229124)) (node (node (lf 10625612834976808796176) (lf 17046741118) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 105565532897448) (lf 5302214727) (lf 68726792429613))) (node (node (node (lf 253969) (lf 1085498367650955440) (lf 253969) (lf 253969)) (node (lf 6789194545579406164104) (lf 102266795671606) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 96114251527134608588390430) (lf 51682550005782)) (node (node (lf 30238247673875) (lf 3227913) (lf 30238247673875) (lf 30238247673875)) (lf 12819243183) (lf 15235342531) (lf 14967054545)) (node (node (lf 120407194820755) (lf 3260741) (lf 120407194820755) (lf 120407194820755)) (lf 1499191) (lf 7969930299079227113608) (lf 132506789388489)) (node (node (lf 2886000675) (lf 13422878792) (lf 2886000675) (lf 2886000675)) (lf 105016045559979) (lf 8781650092566125297862) (lf 132507057823917)))) (node (node (node (node (lf 1597575) (lf 69826572574767) (lf 1597575) (lf 1597575)) (node (lf 55528357437477) (lf 12215001142) (lf 55528357437477) (lf 55528357437477)) (lf 4094124061) (lf 6107603027)) (node (node (lf 139273) (lf 138554908639444) (lf 139273) (lf 139273)) (node (lf 129204361715875) (lf 116561118134336) (lf 129204361715875) (lf 129204361715875)) (lf 9371810785588751548574) (lf 51133398278171)) (node (node (lf 48930482233367) (lf 3227927) (lf 48930482233367) (lf 48930482233367)) (lf 91882494649641645356941328) (lf 117111747289283) (lf 15772459235)) (node (node (lf 12684861589) (lf 3342687) (lf 12684861589) (lf 12684861589)) (lf 9076653869361651925142) (lf 129206509461699) (lf 130307900334283))) (node (node (node (lf 1368199) (lf 1144046262788374734) (lf 1368199) (lf 1368199)) (node (lf 3691323431) (lf 16107315312) (lf 3691323431) (lf 3691323431)) (lf 139100906021021) (lf 51132995624981)) (node (node (lf 5570256915) (lf 139104597409980) (lf 5570256915) (lf 5570256915)) (node (lf 4094009381) (lf 128657088397396) (lf 4094009381) (lf 4094009381)) (lf 106115691323553) (lf 999919527894007962)) (node (node (lf 88520954912905) (lf 3211559) (lf 88520954912905) (lf 88520954912905)) (lf 450611) (lf 5302198343) (lf 130307766132963)) (node (node (lf 14966595743) (lf 10201636888) (lf 14966595743) (lf 14966595743)) (lf 532537) (lf 3984911095072614334532) (lf 62129722712109))) (node (node (node (lf 630829) (lf 132507192107185) (lf 630829) (lf 630829)) (node (lf 26940786663433) (lf 139648178307096) (lf 26940786663433) (lf 26940786663433)) (lf 69823350956079) (lf 1098995421161226388)) (node (node (lf 46731190542357) (lf 1148553160883421374) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288719399) (lf 138554572243056) (lf 3288719399) (lf 3288719399)) (lf 5033746499) (lf 69825364451359)) (node (node (lf 50029859659795) (lf 3277117) (lf 50029859659795) (lf 50029859659795)) (lf 3825623077) (lf 396360752573235208) (lf 9003074083391570215076)) (node (node (lf 10805829785) (lf 1187975) (lf 10805829785) (lf 10805829785)) (lf 1531963) (lf 7449731143) (lf 110016824868412175078228012))) (node (node (node (lf 647175) (lf 679987) (lf 647175) (lf 647175)) (node (lf 8560118009301034123400) (lf 119858981978166) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691405471) (lf 5973385241)) (node (node (lf 3691192343) (lf 3244301) (lf 3691192343) (lf 3691192343)) (lf 16040452267) (lf 46734143692867) (lf 14899937488)) (node (node (lf 981871590655615122) (lf 3195211) (lf 981871590655615122) (lf 981871590655615122)) (lf 34638307581975) (lf 8560262142083443753096) (lf 131957033566408)) (node (node (lf 3615787041520735256611) (lf 14630838362) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 103916399583387) (lf 62127843434569) (lf 139104127590573)))) (node (node (node (node (lf 873787397950718084) (lf 69826438324303) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 95119098552483) (lf 12886089792) (lf 95119098552483) (lf 95119098552483)) (lf 4362575917) (lf 680003)) (node (node (lf 1187977) (lf 68726792364093) (lf 1187977) (lf 1187977)) (node (lf 1053937981860438178) (lf 131954281152576) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1581121) (lf 423388948615282714)) (node (node (lf 3246879176145877778452) (lf 3244315) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 106114751783081) (lf 125907840344261) (lf 15772442787)) (node (node (lf 2214846487) (lf 3309933) (lf 2214846487) (lf 2214846487)) (lf 1515577) (lf 1053955576194228418) (lf 131407411962027))) (node (node (node (lf 9740061028098951421958) (lf 1144045712696787118) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 3691372583) (lf 17046839422) (lf 3691372583) (lf 3691372583)) (lf 1135012671898730668) (lf 414379549934633028)) (node (node (lf 12013707411) (lf 8523726910) (lf 12013707411) (lf 12013707411)) (node (lf 11611234469) (lf 125358956118106) (lf 11611234469) (lf 11611234469)) (lf 106115288670369) (lf 68725718605901)) (node (node (lf 119309428007061) (lf 3162411) (lf 119309428007061) (lf 119309428007061)) (lf 3959873587) (lf 113812943986883) (lf 130307766132933)) (node (node (lf 12819095703) (lf 12885991488) (lf 12819095703) (lf 12819095703)) (lf 35737953443865) (lf 14027432133) (lf 68726792478797))) (node (node (node (lf 1679505) (lf 132507057856721) (lf 1679505) (lf 1679505)) (node (lf 252227970163589128) (lf 109962437656616) (lf 252227970163589128) (lf 252227970163589128)) (lf 69823216705591) (lf 6376022087)) (node (node (lf 86321931657363) (lf 3219847) (lf 86321931657363) (lf 86321931657363)) (lf 4228243499) (lf 6644392003) (lf 14967070927)) (node (node (lf 10404368998033204142098) (lf 3244351) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3422855189) (lf 119311039013061) (lf 6644359207)) (node (node (lf 12953329821) (lf 11275395112) (lf 12953329821) (lf 12953329821)) (lf 34638576115755) (lf 14966989007) (lf 132507057873069))) (node (node (node (lf 9961593105864873607174) (lf 2007251) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827831894059) (lf 138550679928886) (lf 58827831894059) (lf 58827831894059)) (lf 140200686117047) (lf 5973385289)) (node (node (lf 100615582834835) (lf 3162383) (lf 100615582834835) (lf 100615582834835)) (lf 8781505959783715651750) (lf 55531042021443) (lf 122060287901856)) (node (node (lf 6241361947) (lf 3178833) (lf 6241361947) (lf 6241361947)) (lf 279253966913847318) (lf 58829979639883) (lf 1925227)) (node (node (lf 11476983971) (lf 15704580202) (lf 11476983971) (lf 11476983971)) (lf 102816351084699) (lf 114912858317001) (lf 9298240007368015970476))))) (node (node (node (node (node (lf 548899) (lf 69826572574827) (lf 548899) (lf 548899)) (node (lf 8338730055520019054755) (lf 17046683655) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 855786745484361882) (lf 14027432137)) (node (node (lf 1433735) (lf 1859795) (lf 1433735) (lf 1433735)) (node (lf 10994736881380184383522) (lf 119859250413626) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 140200551866551) (lf 14564368537)) (node (node (lf 819742003801809030) (lf 3326223) (lf 819742003801809030) (lf 819742003801809030)) (lf 35737416605737) (lf 11953868503918762827842) (lf 6778806339)) (node (node (lf 6241361941) (lf 3178845) (lf 6241361941) (lf 6241361941)) (lf 135802102669479) (lf 12175328519692063694914) (lf 495455339820105802))) (node (node (node (lf 1105927) (lf 140203907735787) (lf 1105927) (lf 1105927)) (node (lf 1026913085091496068) (lf 14630469649) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 8389107757) (lf 14295916739)) (node (node (lf 1543675923) (lf 68726725247036) (lf 1543675923) (lf 1543675923)) (node (lf 3288703019) (lf 125357748158536) (lf 3288703019) (lf 3288703019)) (lf 292768064666533920) (lf 122610245066907)) (node (node (lf 84122774184073) (lf 3277089) (lf 84122774184073) (lf 84122774184073)) (lf 132504104607917) (lf 8412670170696942895236) (lf 55531981545509)) (node (node (lf 6375596059) (lf 3252619) (lf 6375596059) (lf 6375596059)) (lf 35737953558569) (lf 7315497035) (lf 1071986469458493610))) (node (node (node (lf 7379382255801213173892) (lf 62129789829200) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 100617059360931) (lf 109961363914776) (lf 100617059360931) (lf 100617059360931)) (lf 35738356244535) (lf 119311307530437)) (node (node (lf 7748434236364146507923) (lf 140204310388927) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15906250925) (lf 128658162139236) (lf 15906250925) (lf 15906250925)) (lf 869299194036617376) (lf 12839492372788973043740)) (node (node (lf 7969822186296669536392) (lf 3326251) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12550856883) (lf 44535120453701) (lf 134706081079493)) (node (node (lf 35736342749209) (lf 15704563818) (lf 35736342749209) (lf 35736342749209)) (lf 106115288719513) (lf 5436465223) (lf 68727060930637))) (node (node (node (lf 1679517) (lf 1085498367919587504) (lf 1679517) (lf 1679517)) (node (lf 128104984289445) (lf 131952670539816) (lf 128104984289445) (lf 128104984289445)) (lf 96111964126363120197550110) (lf 51682952757270)) (node (node (lf 954848892909928580) (lf 3350935) (lf 954848892909928580) (lf 954848892909928580)) (lf 4058562945784431853606) (lf 15235326147) (lf 140202699612367)) (node (node (lf 120407060603027) (lf 3178821) (lf 120407060603027) (lf 120407060603027)) (lf 30789681315860) (lf 119311039013001) (lf 6577242150)) (node (node (lf 2885984291) (lf 12885426183) (lf 2885984291) (lf 2885984291)) (lf 270248416591036442) (lf 14966972615) (lf 139104127639725)))) (node (node (node (node (lf 1597573) (lf 7584211023) (lf 1597573) (lf 1597573)) (node (lf 3020202019) (lf 11274616849) (lf 3020202019) (lf 3020202019)) (lf 35738222026781) (lf 8855378520966094717072)) (node (node (lf 1695919) (lf 16980549861) (lf 1695919) (lf 1695919)) (node (lf 129204227498147) (lf 138550948364346) (lf 129204227498147) (lf 129204227498147)) (lf 140200551833759) (lf 1794139)) (node (node (lf 13745439023113) (lf 3277077) (lf 13745439023113) (lf 13745439023113)) (lf 91880723694654925561987088) (lf 112713432342723) (lf 811043)) (node (node (lf 12684861595) (lf 3342685) (lf 12684861595) (lf 12684861595)) (lf 135801968320663) (lf 129206375243971) (lf 495454789460115498))) (node (node (node (lf 581639) (lf 140203907735727) (lf 581639) (lf 581639)) (node (lf 30239321546787) (lf 15704342545) (lf 30239321546787) (lf 30239321546787)) (lf 106115557187741) (lf 981901281160872082)) (node (node (lf 1812127763) (lf 16980541628) (lf 1812127763) (lf 1812127763)) (node (lf 3288703013) (lf 139651399532616) (lf 3288703013) (lf 3288703013)) (lf 106115691421873) (lf 122060489244826)) (node (node (lf 119307817394327) (lf 3227941) (lf 119307817394327) (lf 119307817394327)) (lf 8855301943827497320592) (lf 4899528771) (lf 55531914428452)) (node (node (lf 10805829787) (lf 1106053) (lf 10805829787) (lf 10805829787)) (lf 3825655833) (lf 6241755205) (lf 62129722712165))) (node (node (node (lf 630801) (lf 62129655382064) (lf 630801) (lf 630801)) (node (lf 819750800901554310) (lf 128653061865496) (lf 819750800901554310) (lf 819750800901554310)) (lf 35738356211759) (lf 972894631594852500)) (node (node (lf 46731190509587) (lf 140204243271870) (lf 46731190509587) (lf 46731190509587)) (node (lf 8707709976289488486564) (lf 131957099724906) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5033730115) (lf 8523604059)) (node (node (lf 32437539397651) (lf 3309873) (lf 32437539397651) (lf 32437539397651)) (lf 12550824083) (lf 396360752573235268) (lf 9003074085041039229092)) (node (node (lf 106113677910173) (lf 139271) (lf 106113677910173) (lf 106113677910173)) (lf 105565532897432) (lf 6375989323) (lf 110016824881924623630630956))) (node (node (node (lf 385041) (lf 1085497268139327664) (lf 385041) (lf 385041)) (node (lf 8560118009301034123428) (lf 105565330604086) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 96114251522628260181950494) (lf 1777753)) (node (node (lf 1677910035) (lf 3326217) (lf 1677910035) (lf 1677910035)) (lf 16040468655) (lf 14161633475) (lf 14967054497)) (node (node (lf 120409073901723) (lf 3293509) (lf 120409073901723) (lf 120409073901723)) (lf 34638307680295) (lf 8560226109437932765320) (lf 132506789388457)) (node (node (lf 3422871587) (lf 14227767303) (lf 3422871587) (lf 3422871587)) (lf 105016045559963) (lf 1712209) (lf 139104396091597)))) (node (node (node (node (lf 1335443) (lf 8523735147) (lf 1335443) (lf 1335443)) (node (lf 6778331173) (lf 12482723857) (lf 6778331173) (lf 6778331173)) (lf 8389107771) (lf 5704933443)) (node (node (lf 270353) (lf 17114783927) (lf 270353) (lf 270353)) (node (lf 129205167055019) (lf 119859653066816) (lf 129205167055019) (lf 129205167055019)) (lf 9371810785588751483038) (lf 52232909905995)) (node (node (lf 31337759301641) (lf 3277079) (lf 31337759301641) (lf 31337759301641)) (lf 97318524526761) (lf 125907840311491) (lf 15369789635)) (node (node (lf 846764701413228692) (lf 3178861) (lf 846764701413228692) (lf 846764701413228692)) (lf 9076626847213796245654) (lf 129207314800843) (lf 130307900334251))) (node (node (node (lf 1630343) (lf 1144046262788374702) (lf 1630343) (lf 1630343)) (node (lf 30239724199971) (lf 16912449553) (lf 30239724199971) (lf 30239724199971)) (lf 139101174472877) (lf 46734814781461)) (node (node (lf 3025491222364862709779) (lf 2089087) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 7315234853) (lf 131955623329876) (lf 7315234853) (lf 7315234853)) (lf 106115557171377) (lf 51133398294605)) (node (node (lf 101715631349909) (lf 3227943) (lf 101715631349909) (lf 101715631349909)) (lf 483379) (lf 598087) (lf 128108474425541)) (node (node (lf 10671579287) (lf 11275378728) (lf 10671579287) (lf 10671579287)) (lf 3825541145) (lf 14027432139) (lf 68726792478821))) (node (node (node (lf 1207006484530167824) (lf 132507192074449) (lf 1207006484530167824) (lf 1207006484530167824)) (node (lf 26940786647049) (lf 100066832859176) (lf 26940786647049) (lf 26940786647049)) (lf 69823350956063) (lf 1098997070629994644)) (node (node (lf 5704458261) (lf 3162371) (lf 5704458261) (lf 5704458261)) (node (lf 4228259887) (lf 139654083887216) (lf 4228259887) (lf 4228259887)) (lf 5570617411) (lf 8523604047)) (node (node (lf 50031738740763) (lf 3309885) (lf 50031738740763) (lf 50031738740763)) (lf 3825623061) (lf 396360752573218824) (lf 9003074085041038983332)) (node (node (lf 12953329823) (lf 10200743943) (lf 12953329823) (lf 12953329823)) (lf 34638710399019) (lf 7449862223) (lf 132507057873125))) (node (node (node (lf 385055) (lf 6577340466) (lf 385055) (lf 385055)) (node (lf 8560118009301034107016) (lf 125356540198966) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 140200686117051) (lf 729161)) (node (node (lf 3691175955) (lf 3260685) (lf 3691175955) (lf 3691175955)) (lf 12819226791) (lf 55530236715075) (lf 122060287901856)) (node (node (lf 1286173) (lf 3244363) (lf 1286173) (lf 1286173)) (lf 279253966913945638) (lf 1663051) (lf 131957033566376)) (node (node (lf 11208532131) (lf 15301640199) (lf 11208532131) (lf 11208532131)) (lf 105015911276715) (lf 62127843418185) (lf 9298240007368016167116)))) (node (node (node (node (lf 1122437) (lf 69826438324271) (lf 1122437) (lf 1122437)) (node (lf 125905424130211) (lf 13422362641) (lf 125905424130211) (lf 125905424130211)) (lf 4362575901) (lf 679955)) (node (node (lf 1319057) (lf 8389492828) (lf 1319057) (lf 1319057)) (node (lf 1053944579064430763) (lf 138551351017536) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 35738356260913) (lf 423388948615217178)) (node (node (lf 3246879172297385738248) (lf 3277083) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 132503030849705) (lf 125908377215173) (lf 1053967672365564066)) (node (node (lf 4228128799) (lf 3342701) (lf 4228128799) (lf 4228128799)) (lf 4362543159) (lf 1679437) (lf 131407411765419))) (node (node (node (lf 9740205143287027277830) (lf 1974385) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 88858040197222780681601030) (lf 92369177608216) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1135012671898730652) (lf 414379549934632980)) (node (node (lf 10403111059) (lf 8523595838) (lf 10403111059) (lf 10403111059)) (node (lf 12684992683) (lf 128657491050586) (lf 12684992683) (lf 12684992683)) (lf 7121298999747529801888) (lf 68725718605853)) (node (node (lf 119309428072601) (lf 3195179) (lf 119309428072601) (lf 119309428072601)) (lf 3691405347) (lf 109964519030918) (lf 130307766132901)) (node (node (lf 14966579351) (lf 13422862408) (lf 14966579351) (lf 14966579351)) (lf 4362543145) (lf 15906513101) (lf 68726792478765))) (node (node (node (lf 1286277) (lf 132507057856689) (lf 1286277) (lf 1286277)) (node (lf 252227970163572744) (lf 116559507521576) (lf 252227970163572744) (lf 252227970163572744)) (lf 69823216705583) (lf 6376022039)) (node (node (lf 117108257235091) (lf 3227907) (lf 117108257235091) (lf 117108257235091)) (lf 7449468971) (lf 3615931174303144902723) (lf 17114587355)) (node (node (lf 10404369013426501156891) (lf 3277119) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 4094107685) (lf 128107132035269) (lf 7449665575)) (node (node (lf 12953329817) (lf 12214255623) (lf 12953329817) (lf 12953329817)) (lf 2287666513556575436826) (lf 16040730831) (lf 139104127639781))) (node (node (node (lf 1302673) (lf 2007219) (lf 1302673) (lf 1302673)) (node (lf 58827831861283) (lf 139650191573046) (lf 58827831861283) (lf 58827831861283)) (lf 140200686117039) (lf 48933972287513)) (node (node (lf 100615985504407) (lf 3211535) (lf 100615985504407) (lf 100615985504407)) (lf 1450033) (lf 46734412161093) (lf 14497218720)) (node (node (lf 2214830101) (lf 3211601) (lf 2214830101) (lf 2214830101)) (lf 279253416822489110) (lf 58829979607107) (lf 61030211084363)) (node (node (lf 12013854883) (lf 16107044871) (lf 12013854883) (lf 12013854883)) (lf 855787295844221098) (lf 14027448525) (lf 9298226494919463764140))))))
set_option maxRecDepth 524288 in
private def p2307197 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x289405180a118aa200c4028a3510d621b43d68773189d315660d888f145a128c518870511222894050809d00ba016c3b18761045a14b462a820904e214dc51087730ff622c262bc33516720de262ac705014602745ae872f16be1ebc2798a21146a1dcc2b74c4b8f5a2d72622c803119d23663d78c1c8947306c04989d1146219bc4478a2d11222894204887910fe311450e83b51152312c51e88d9066a285438280a30142020c040883d102e21ac3b188bd146a08b422287af10920e4c1cd872d094603a4099835d023a2832625cc1b111e28b44488a25188a28741da840900b6016421d8a3113a2024c6258487142a0cd446c4c4b90f221fc60d888f145a22445128c45143a0ed420488a914621c1405180a101060204467880310721d8c3b0886f045a14dc51087731422085c11a836b142a035c1c9839b02662832622cc1b112228944478a2d14622744050809f01263114204843114320cdc62588d9073a131c2228a3d066e28c44478a2d0e0a2244512887d07c62d640a68a29117e314e36586ae91b31c1443b836506c6186430b863701b2084410c80090e56235c3dc88d918a323c402b4c4b8e0a21e46288c4b119d314619b887d0142027c628844518a5314619b87050142027c1f1814d18a2314e263839d06ca0d8c06b8217141a0f2c5084c5191961abc5ac8a28988b28c46228c1a989b1b2c37d4c45988a2244512888f145a31343828c4b102e28f2627cc1d144131362228705117a28f4625c4771432312619b8c478c2621da622c0a1013e1312621c4091145310620b88a2987f0cec5844c3b888a0ffa60dc0a3013e1bec3658a31147219bc4e880931876289444986870d0a28b45068a210e0a1edc395872d113e13dc1088219187e28f436f8a290c36306c33388f101de2c2646c8b08987f028404f8af3117e228450e8c3d888a10242624c3b8146027c37d86cb146228e4050805d00b630ec35c8a290dbe28f445d8803100e28d4435886d0e761ffa61dc6cb0cde184c6188a0d18731a2c61bca21186b14dc3324c338f6e227a618c613185930be6148a14985b035c31f4c2b8f5a227a614c47d098d309e21088a2984b1c2c611c80315fd308606b8364983f1ec444f4c1d8a061caa60dc6bd0d7e015a4b9c9a912e510fe27185b90a5110f621f8065087930664488c1717061fbc4554c17912222ba5e5c60b17952e0e21c8b82982b16fc2de874c98270f141c94c1198221fcc4554c11971a22aa607c1dd0df1302e45587f30fea302a606c8ab0fe21fbc605c06b087222ba604c3b70076048a603c47d11a130161e58c0383be0522600c68b0df92ffe19484c097fb09041394bfb900622f25fcc80311752fde28f865697eb114c45e4bf3845a0e5a5f8c453117d2fbe03e846717db240c4d1895e97d708b43b44be98d9e2f9e22688be97cb10241b54be38e162bfa5f0c71511192ee62e48bb8932326a44c84bdf863a12fa483c07d11ce241a5eec41707c52f6e44487a497b305c435a4bd790ea19025eac171080d2f4e21888ae97a31fac0354bcf904222ea5e6c7ad11412f2e3f5886e976f1fbc5db4bc9901a2f1e3818760978b14dc5e1c7030ecd2e6e2388b9a97830d1c2438400977f208c45e4bbd85ee02425ddc52d0ec12ee62e588ba976f1fc40354bb5902e1daa5d9c51b0c992ec619e8376923326a448c4baf8d9622fa5d6c8bf0bae22f25d5c07d02ba23fc48dc9ab12352ea61a3843108012e9e22288be974b19942ea88ba9747204c45d4ba18d9e22fa5cfc329098d2e7636e85970d612e6e1a38394973310841b54b97905a2e56302886a97271c2c3b14b918c2619025c7c41111452e363fa806a97171b2c45d4b89866a0d9a5c3c6250d5d2e162cc86b4970710dc0354b818fd222b25bfc61110ed2df640688bc96f714d43b04b7985c222f249bc9a7126d2dde03e85c501212dd63b6851f0ae92dce3ef88ac96e314ec33285d70ec12dbe296866496db1c2c43b4b6b8a6e154a5b4c81711792d9e3f488aa96cb186c366853b0cc9250e48f89a312852d8e19b841706c52d8630e887696bf140c3974b5d8e061cb25adc7c70f92015a5acc61510ed2d5e26785a30b0214244b989a912cd2d563a9874f0b821fb40354b538ea61d3c2e0852296a30a643d54b4f8e0a1ebc3c44b4d8e0a1edc3c34b4b8b320a6400e4b498e0a1e3a5a3c293080d2d16457887f07fd2d0e2dd88aa9683222c1f986ae967f1c644464b3d905a233259dc7af0e552ce607c80f715d52cde3d78805108d2cd6104836296670d8c598c2090ea92cbe0b886ae965b03d41bc4b2b846a0dda594c8af164f21e44664b258dd21b9c0484b2381a20d92590c8db00112c7e068863e9603002410c8b00963b18b4315801c963710d457e4b198f4a1eac16685bb00d52c5e419883101212c5602b81cb11e626ac4914b1391fe2c4602b8b0f91ba23ca586c8050ec52c2e46c80d11613235c0044b078e3616643d44b0581b22c0e0048b0180ae235c4d488f095ff14dc3b04afd8fce1f940354afb8b2e1b9c3564af9912222ca57bc45d11792bd63e08af388422282578c87d10f62bbe29e859309e12bb61fd86ae95d708ec11e8ae9801201f446d89ab11fd2b9e47f807c95cb0cf443b4ae389ce138c3d14ae18792052256fc67714e12b761d283b514dd2b6e0b9800b00d5) (ReplayFast.packedGroup 6 0x17bc2b64db1881222826d7c7c111412c761e283470726090c1228b9b13e228944e08b1d0cde19dc33d8aa3149203f40218d7f03be00740a580910a7a180c2b98263097e36b621780e69b571f5c3ec88949b4f1c04381870b15662ad4289859509e12c7658e8abb078a0d1c1c98245045a2e6c0748da7037e23426d3c9f1144a02446d388d510062c5c3b18da98e162ad26d3c6cb0dce199c6d2c61b15612c761e28347072608b45cd80e9163a2a8c29b87671b4721c43344b1d963a3686401880d156e367e19487731a9f18344364b1d878a0d1c1c98243048a2e6c1a38393045a27c451289c111761b2c3678ab1163a1d8c3b487010e061c2c29b8d4f15662ad45518d9f01222d2e0b78101080e2d2c35a4d9f963a165c35a8171003a144c5784d9d8a3a1d325e8c40707fe063c58c47f98fda2f423fbc7f700d21fe26cdc3b5074a2a542388a729b331c0c40687629b2f0cf422e83e29b2b2bdc45e8d93889a29ba24ac06700ca1fea249c6ad059a063c5a1806a87331254045849287230e6444283909b2314dc3354d8f81ea19aa6c6c4651b171b6445f4d8981ea19e43344d8785ea0a726c2c5c70cc9360e03380690875360640287b1108d35fe23d80ff072935f6545841115352d4e5a98d7b804a1d4a6bcc703183935de19e8d75888e0dda6b9c21f0e9d2ef601a8bbc9ae320bc24488ce9adf0c7c417886c9adb008401286529ad7123c4684d69866e0cd45364d678d5e1ac4277859c9acb26a447e4d6389c616726b0c021032a2eda6afc021004a19524d0c9a91341357603e80fb1206268c48b4d5b876a12aa6acc33706c5355e243839a9aab0cd45964d53861a213a6a8c6630aa9353e58e888c9a9b1c0c6734d4b8e16205c66d4d49866a0e941bc4c3d987a22f26a3c7a1080d351606281729a87035c3224d41878a132269fc7ad1a7b200c3d24d3b8a06191269cc445117934de22284aa9a6b085c1b34d33902e28c2698c80d0ec134be01d825a9a5b1a0c695c03b0aa534a622283929a4f28745c78a189a4b186c61a4d238cfa18f2680cd0114413486279863c9a3f113445e4d1d888a2df268dc33706c934661048c589a2f28c43d78765194d34561ba87689a270de459c83769203240403e4d118a6e19a2680c8031a022bfa617c39d185d343e07481409a1b1c4c43b4d0b88ba22fa652c01902e23292684c0e906f1341e3e0872a9887310c5e04d05846a0dea681ca31104e21aa680c8270e1628c267fc7ad114933f641d87a299f728b467cc7c1113d33de2388a1899eb028404f8c2899e72014385876096a31c745a84cf1866a0d8a677c40919db1eb44564ceb888a233a65bc52d196d31162228c45109133a610b8b5c99cf085c3974ce597f221aa671cbf90f4533863d6872a99bf203445d4cdd81ae0d9a66dc2350ec5336610b8362985b1a046164cd788160f8a66ac33510ed334e3098c3499a31084667c21706d53336186825c999714b42b64cc38c261b2c6614cc98ce6331e309866691b31c1446c4cc58cea30c2661c6730ccd33060748666997f03d43334cbd861a212265dc6df0df532e6309863c996f200c3b04cb5900e22ea659c7050f5e1cb2650ca310eca32845068687144a1c143458b5f144132c62798640995f1c14656c7b70e5932ae19e8c469953205c45d4ca199421d945188ca78e0a1cb2652c59d0d6932862518ca10f5a28c43db88ad1471328e309863e99431024064876507760daa64fc8170ec1327619e83789937205c3b14c99878a09b23b2c765042e284264bc25309493256280872a992713dc648c52f0aa5323e30e8b08991b1b2c3564c8b81ea31fa644c4f30ca9321e3d68af8990b1edc4504c83846a1d9a640c6170c322c0a63fc44706f131f638287b918f714143954b3b8e0a2cea590c1c901a6047246dc9ab11b5237646e84fd16412c4e589807c98f314b4334494781ea19a2473c9470b02239c4bd4c77856a0abc2564c7581ea31ce19a837a98e303d41bd476594621c143b28a350f5e2014104866f0e561d8c42481e5055e09444e880a1013a024c3b18761108e212411684cd0b52151c2e3826d073a31c446e88db11e625a400480570a0e0cec067861906ca062431f4c7185aa274404988ff126a252c03e823f061e114407c8c6f866a0de2636c78f0f12169c2c04c6b8f6e2bca634c81717e9319e050809d04da09dc116877318ae28823b2ca31014602843b287ad10d621bc401877318cd30be050809f076a0e946178a1c98cf2884632c70515fd317606983649723035c5c84765841228c438280a1013a1cac3b2839d04da08b43b18a311006205c51e8c5d18c70e9450a4c5d912e233c23e8c1b876a28723b2ca310e0a082427987651442028404e8c1b04da08b462b4c1b94621c1410484f30eca288427b8aff1836315e29b8766989f102c2534c1b902e28f440c881b100619bc0f28c1b142a313c3af8817147a206440189d10126234c3658b390cd5313e2228a1513a2024c62b4c1b84a227441b68897078a08fc4678a1d126a111424388dd1432236c19b840b07c6002405483648ecb028c050809d0ee621b4138856f100608b429687648947306c4478a2d094631746278a1098c309c44018c5f845a1d8a62ec21716ba316e3d688b098b30ed462ac33708160d8a627cc1b111e28b451887051122)) (q (ReplayFast.packedGroup 6 0x119403e88ff135623cc7058b5a9b7b061c45148f99c3e2c7453983a5066a094451184c1081210c455c8dbd1142375447c4d659aca01f270fc80d162d387643c88d09c370b0414e4dbf8a6e362258bc75715462aec58b83cb14921a0c58e8a73073a0cd46df8dc781ea2c9629b8da2962f2c74539875715460e9433b8e1b05fe0c741918dc7066a1274592884d109217bc3d68b171c33373c55c4b178f5a27c451289c10f821ec45598ab51c32075c0488b170dc6234a70cc4c3081210bc1b1806b0412386458b86e50df52c961ea8b249c370cd44f88a2513821304263840903be0d8c5248047041203d46ed826c9c331c5446787a310f216e43aa4e178ebe0dda70ac2b706c5384e2aa8557099a1432708c42911452c3e17282e306ed23c645e846308ca2c3c3e48e0f16b623c447989a9135623f44a5807d061e17d44264e0f81a610a41b24e0d866a0e94705c429114638260c383649bef1ab455848f98f92228c1b183650436061c49888f916b52c3e45088471bee10a421385f7161d381e02b88f9932623e2702c6cf1c07186c3324e0190e21caa6ffc88b080137f63d687549bf71ec44504df990ce16fc4364df790922284213830e9beb13cc2a74df3836a131a5f6c33501ea0e8c1bd4757963a29cc24e8251144627bc2a28757073a0f2c524833517da2aec33d80f506f2118c2328df311761d5c1e58a49163a29cc128849d0a8a0e745f68da1157537ce36b807d120623f44d189a9124e23a4020811f0242034c0e64ded88622edc6f5c1dd098937963818ab29bc3223c6054bed866a0f5451189ef116e36fc33d80f506f60de41708dd51b4614ec29c8de1033e2fb26f0c121023a010406588eb11b7236c004496f932625ba6dfc80311a61b2c33d80f51b7e0dea6e4c0cb016d37161878b0f80ae2c3c4a54dbf8ebe19aa5edcbdb07fd25ae4d3896a96ef0b5c16a837696970a5c1ff4757963a29cc51289c116961dc419a8dbf14920e8c6f683230eae220443c8b77081210bc1b1806b041214743a94b77963a29cc6df8a4901ea2d2c1d183350ee237b4191875706f608b4442887911020c7451289c1098610041ff81c50316371403582730a3a087c3a687e105391d5e58e8a73169636fc52483a3066a1dc45bb8dc5038a1d5c2614c11911e30425bbc54504a2288c4f78dbf14922d2c33d8b1d14e60e8c07a83350ee20dec116827304120d8c20484c3038a048402088e9135223f41bc82e11bda0ca455b831d05fe12744f88a251b922aec23281d716ed3726524867b11a21bbc6f24dc58cf637826dcc0c906c936b62608dc504ed2d2e5598dc910f22c745398dad149203d433d83af16960ca455b8df3063a0bfc24e83d511320cd46dc4969935625a25a5cb1d14e613042638409038a378419a836316960dea6d6cdc910f236b45598deb06522adc6f9831d05fe2c74539849d07aa226419a83a51b732124592c8b713e2288c4f78a251006234c3658b251562186c333866501f21d7c6e883769b5b010c4e08dad1b7137ce3d687c1157237c621888ac9b932acc6f68329063a372455b4dcf886222c26e4c9f1144a373c55d88cf11a21b946e44ded963a29cc6df8a4901ea13042638409038a0cd41d1867b06c60dec6f08b4b84122d2a6dfcded1b7d37be3d78ab49bdb010c4e08dad8d16077c0a58dad098537ae0218ab3163a29cc24e83d5144627bc2608409066a0e941b1820904ee09b43b9822d156e0dec6cc83770e0603e46e887629bd307e41144de7808605026f2c8b70ee20f5451189ef1bca21346d185ef0a5a15ca6f2cdd10ebe06b43354de383fe07f41ff4de18072010c52480f5075e04826efc0430ae936b605c8dac9bbb200c46a4ddb845a0dea6ecc8031715375e44788ac9bab08ec38787628eaf28944e08409086210bc2168363157201ac104851d11421eb43a8c75110f61d5a6e9c6070ded3746407881117db01f45f6846a9b9f20346de8ab9086213046e6c2ff18b621226e5c29907fd37262f580909b8f0ca455b4dc588122cd26dec7c11092228417f840909812f664068b8a969708b41364b1d878a2d2c1c8822d163a225c55d8dbd15662f6455185370ece1da43858803101a2ad455b87d71b870ca43b7886697b336f455983c516960e441218245163a225c55d88830ee22f64401880d156e369e1948d4e97b30e4411689f1144a1d8c45d87690d961b3c2968ab117b202440eb816f03852f663858ab513e227046d3859717b200726dfc04303be1a2c0a44dbd878a2d2c1c8822d0e0636f462b8aa29b7b2c7438183c516960e441168897157636643b18ab71b77200c6cf4db98cde19ec524804318092d2e1e28a2513822d2c6dc8ab706521dbc26384c1032610b45e5806a9b7303a458e88971576220c4068db91b7a2a8c29b86771b4536e640688bb0d961b3c5588dbb1b712d2e58e838f01d20f144f88a2513822acc5a58ab70652131c26081b1032610b40358dbf154619dc6c886cb0c1637060ef868d0de936fe3b9827504de010c114801702052d2e58e8703112e2aec441880d169636f457f8aa2969720341a389f1138222ec36586cf156236e40db8b4b080e2ad413c8b4e9b7b0f144e080fd0086077c34584c31b5a052a6ddc1b70d5d36e64f881031b6f02fc3574b4b868e2d2a6d1cda30ec136d61ac88a09b67) (ReplayFast.packedGroup 6 0x268c728c7050e5539067208acf0f6e2b226bdc0231af5393e22e83e09c9b2b345358a7f0e06320a725c1bf0205392628d856c9c8f14442b64e45837e0422721c09d009139063d887c1158d38fe005800d06a138f652580f514e938ee20b88a09c730cb41638e3785761e9271ac021004a193a719c351006600d41c84e3180ce05ca714c7031bd308d466cc8770ece19841bd4ba98f4627e44004a098eaa27d60fc89f4940b085c5b14a01866e0ec466c49fd8b3213c24fcc7a305821eaa4fac2bd04490e9e19e8447074e2caa4f8cae30e2a14842cd87a293db08545ae49e18ce2334a00ec9c9003927764e089e093b326f44ee49d5937227624e5c9cb13a9274e4e689d29357271c4d549a9937e26a24d3c9b5134d268e4e289a2933326dc4cc49939376264a4c4c9c3131127a62388ba8812326cc04849839366260a4b2c9b112c900c600f8030804f26b401349e5804637a24d7c2e91c51012600f8048808b007c0224047803e011a01fc095007d00f604a803c80830254020403f805200fa01ec029007901060148040812326bc0484015802a0242009c013012100460088090803b280400e49e193e200724eec9e9003927664f0801c93ab281400e49d3941200724d5c9fd003926a64f6801c934f276400e49a393f200724ccc9dd0039264e4f2801c931327d400e498393aa00724b2c9d30039021e043801c810b021400e4037806e007201ac035003900c6018801c804f009c00e408981120072019c0330039015e4b2805680132594004496392ca258a4a8c96512a124a64b289289277259449d48ef92ca23ba03ec99300f9238e4c988e292f3264c4c14975932625e247bc9a311ed23964d188e491c3268c470496d934625b246fc9a711bd24be4d3892e922b269c48a490d934e2432476c9a711d925664d58998927f26ac4c4493d935625d2499c9ab127d24b64d5892c921726ac485491193522562482c9a91279240e4d4893291f726a4488407d920a01f247bc90300f9015e47d805691eb23d402b48e591ee015a004c8e50011238e471800891c3238400448df91be0022717c70516b137464068dd09b2319dc6c84b3980562ce2575c02d15d532963168ca491e31c544784b2187662c82716c80517c52ed63858bb49aff0f1c6bf431381320c4a188c09906210c5604c8314839b025c0e641cb812e072a187c099061d03ee01580fa847f00b411f45f9813617e22fdc09b0bf537a615e8de89c5302847144c07912e301a2a1c0370a8514fe01b853e8a8300dc2a04527804a149a024c0310091183e051860e81cb008407240e78042039a196c0a106590cae050832a8663028419841e1813e0782022c0310089011e0188046820700cc08141078066041a082c0330209093601a824c821300cc0844523804a148a197c0a1065d08ae011822a849700d4125424f806a093a124c035049114a601285288a4b0094292452b804a14aa114c0230451089e0118226844b008c1124d638b72358a21fc025087d235e381870d0e1e002410d88d7135224aa715c67b197d38a615d832e9c4f0ecc2534e25808605226e6c807117937062cb86ac9b43370437d4d9b8a6e3812348cdcd0d2211c45398477157627c4512847308ea02442e284450c0a366c71283cb149222f419a8329144627bc4018da110da21ac551876f0f5a2acc381872b117e0ddc1bc84f7035603b45754e2593e22894348847308ea0244302832908ee2aec2228e251c4e22f26cdcd9b0d21389e51289c11006205c43588fd156938962178e2383ba1322710c7d91159387e2cb87a29c3317ac2ee886c9bef219c2ef886e9bdb010c2b94dcd8d2211dc55d8d1d156d2dce4478b729b5b118c45e4b5b8086052a58ec6cf11752c5e3cc86b291e7062c26148f18fc21e8c2dc874c8eaf06ec2004691962e2c745398757154627c451289c111e60e741e58a490d0623c455b832916b61a4455c8431098a07146f681dd03ae36b445e84651b991a465ad88f1156e23cc58b8a25138222ec3658691085e12e4216806b11ff182c37d4691963a29cc3ab8aa3162e23cc1ce83cb149223c455b832916b61a0c45e846511760cd44f88a25138213140e281dd03ae37346d687ad113e28944e088ff0d222ad26e6c33513e2288c4f78a251b9a2ad43858b6d0ec61d8426b83750a6a2bac065811c8d231b2c3858b6d0f0e184434885771bed37364158829012136b643588670c161814134806b01220a241674b5b91e22adc1948a2513822d6c55c84311bda22c25adc80311e22adc1948a2513822d6c204842f085a228403587ad0c1621aa5adc80311e22adc1948b17144a270426281dd102e2ad447fc8fd10d62f6c305829100d523f63ed87dd00d523c63ab8aa311e60f2c5248b1d14e60e7458b849d04a2288c4f78a251382387c4788ab9086223f455a88ff03ba373426248fd944627bc65a88bd035a23f43d787ad1bae2aca47ec3351092211c5bb85f500fa23f44d48949061e0ac4157836291ff2bf445848f985220ffa478c33511e123ce58e8a730eae27c451289c111e62adc19484c1098e1024218842f085a077c55c806b008e0cd41d2860b11420d8c6d687ad04121dbc435826d1566200c11687250ec523ce58b8b1d14e61d5c5518a2313de387c47c82ff109a21242fa87ad1c320e9419a88bd08c6))) (q (q (ReplayFast.packedGroup 6 0x23d480bc8770e22237a80ac52f2005404e47d8b090a5e3e42808c0c90ca9322630d8e88990f18944488c89190d403e17082d704b94036310900b8e1a21da804c891200f18943284fdd92d6141a7c6cfdd039507ce0f98f8c9f3b381c4a28417066e3e725b7c61316dd4016187884e9fff0edc6104f9d96c63e747ff50038c3a1992800c3090f9221227ffc3e704160a0a7fec6130cc93fee78e8baa9ff30d2c1a489d89eef0edc62e8f769fef102c75e4ff59cb61aca7f9c40906c93fc62f0859c9fbf3f7c3564fef8fae1d327f6c8db1f613fae48282829fd314bc26f4fe78bee1ecc4234fe584f20f82643c3b91e0e3c142048c869fc71a742d286a29fc3160c3514fdf83761aca7eec8f7124d3f6e01d8fae9fb303bc46d861d10ee3f5e26c86649fab091c1c94fd3831a02ec0724fd191262b2a7e7c23517613f3644886251abe19343288b870d5a03240c680bb02e6138c2dc8365011a01fc204859d15fa2be2704c3371c113f2e38487070b662c0a5d5c33706ca0f8c1f080d1034e2eaa7e2cfb11f8a16ac5884fc988be11847b386130e1e21da7e3ccdf14cd382620a8e089f8b22e47d888471f8716cc5884fc185060fa27dfc20b06cd3ef63ef87549f770a0c0f6825a98bb0cdc20a8c5c9f7323a401e85549f6f09e43d24fb587723c727d9c41911420ab41f04eb7902a3ada7d8c46108be2b9a7d7cbb90baa15527d6c7cd13d93aee19e8eba9f5703840cb4fa989fe155a7d3c417066e31047d2c3e30d2622fa7d1c6b918813e864068ab68347068c057815c9f3f1c0c3974f9d834a3de27cdc91b02b93e6619b8417188222842d98ecf1c1e3e5e36288e513193e562d986c5131e3b3c02b4f9380262662750cea101b53e463358665016603ea7c7c0a70c3e199a7c6c78505053e2e28f87509f13224c04a809b06ca032432a84f30a3e3e1e2ab8a1e9f0b224c28f864c9f0735647678f8184162c0a7bfc61f015e199a7bec5190c993dee50287d09ef30cdc767836511ca02a448f815c9eef3b3c5884db99b7219427bac91918a13dce06c8368974b1b5c5d24f718dae2f3a7b7c7cb16053db61dc8337082e31044508ef31ab23c741b285b30416034431a8c5111ea237c43b8919120a1c440ae8f6b85060f9a7b3cd651ece2b9a77ec891115622bc3128efd09253da606a81229ecf314427c88da9ecb24f45734f638baa19927b0c7090e0e236a7afcca30b5e19027aec8bd1e77175c30986d910ee1c243838f3a9eb7185c30c88da9eb31c543a74f5783fa0a6a7aac0d901a2314447a8b0911da08c401f825a9ea72a842238a7e9ea30d241a589d29e9f140c3204f4d91da00fa7a5c0950132097a7a4c14d0d5d3d1e281863d10e22d7a7a2c2d905c609627a1c9ad13a237844fb4f419362024c6f08a2a9e7f18f479ec4d310ed3cee47088df123e24040ae82df07d13ce631f86451dce14146284f3791621abc799c4091e652c7e30c8b1e89f3185c27c863c9e6b1abc799c14d07c53cc627987549e5f223c4574f2d81a21902795c5030e65250e0ae894305053ca64e287df0fd2271c40389c89e4f2b244038ac69e4b2a6c4038a9c9e471c14790c2170e593c7e38e828f0f493c7619b84151e3703641b24f19836a131278bc015002200d278ac03b04b93c4e3eb877a9e231e242d3878e9e1f1c543f187549e1b00ec2ab4f0b94be223c55989ef14463b7610b870319d2208c76e4f098fbe1fa45188cb514693c1e10b8d589e0b085c3994efd88722e0c5a185c10d663bf432a4f03901a2b525d5c2df1755124e45788ab09261aba780cca715693bfe2f18d629dfb02ec72d4efb8e1a3be63878ae89d63185431e869d0d3622fc45d81570b4617447584ef7900e2bda77ac2ff10993bce1dc8ecf866e3b3a778c3671ddf21c431b872e9ddb203457b4eeb8416084c6404ee98a5a2f22773c6170c322c22772ced910ee3b8e31188de9dc3224474a4edf842e1c0c6748bcf1dbb1cbc57385b116213b6e3e98057133d3b66388862110ed3b5e10581f49dab08cc1188ae89da713cc3a9874d05960892768c30d09493b3e2098ecd84260d8a765c8931d931f7c4554ec78b0625cc6284ec58c262db2761c75911753b0630d8b6c9d7f11745954ebd861a0ec42524ebb88ba0de275cc7590cc93ade181884c9d6b1054759c4611d63117c5894eaf866e3ab630d88769d5710241b14ea98e0a21da753c7ad19d13a960ac8b029d47244c07d4ea1921a23d274fc9cd147a2b4c74a8aa09d3b28a400a80110026262274dc3371d153a66284800912e13a5e19b88769d0f3a1c0ad4e95915622bc21c8afc9d270d241244e918a0a18f2747c61b1d1b0cdc7444e8b8c263a2638188769d0f246c5734e85876a0ee452d4e8387720e9452b4a0188162802740c28b0f4d39fe2ee85e70ae539f62238411094939ee14c8bd09cf32a2c54d844707c539de53c87b714ed39d60dd81749ce70f0c01d825e9ce31fe403585210ea939be17a82f9040d39b614c88fd0f4939ae47e87a29cd3023c2f187ab13f20a6a733c5e70bc613c272ac5e70a85326e3858c9a9b27364c72a4e65889a11745374d93917e342c6c94e599cb2398e56987b7159939866858a7b196a29e272fcad315ae397640287869cb706ec0b94e5995a639445664e578e061edc3954e5595022fc45364e539356) (ReplayFast.packedGroup 6 0x732821c4091ab13f3637c86ff0bba183a4e1c217196525b64b68a671386296c7e4c44d16f92fde7f287a4938725b45348a6717ee270a7aec97d0bf12fde4ed89b71422283c534833707aa1b6436b86cf14c2378477e8a6314be184c33988771aa22b9c49f8f6101a22c7c32085050e4e3dcc36449c394ce26dc508833717ee297c3098e8914c6418c4e14f3b89e603243204bf7936e284477089c3996a29924b6c96d13860ee479d8fcc938725b4721849d17ee413c4e18cde9e87026c04c884c9e83032475ac6870ca1354622f8c87902a22f25c6c7f31719270e1dc8ef30d960f5436b86cf20f6354484289c31e823d0c40388bd1fce321c77e904311b2420a643c3b9157a27cc75a8f0693870ee484286cf1de60cdc01089ad138a270c10b8f07190e0d9c20a89c11f9203447ae4f438772354484286cb0d9e41ec1ea8f411e8641e2842cf4b042e28aa83cc6d707723bcc40688bd208641e4841c9f71f91410e1dc88bd088a2bdc5598a731e0e410c2049081949241fe0ef83c7098541e6783850308123d3662d8f049e873bf47708abe9e831b3c1dc833707aa27ac50f8aa5154e3bf410b8aa306ce035c7a64d518d9641ec1dc849d0e42223c7a09079100e3d0c6f088ab137e1eb433b88471aa217bc4da81df0df541f60ef86870df141ee04f80a30df541e683989c71bc141de0ce81cca0eb13fc2a75073911e418c838c7150fbe008c0128754a0df3d8443b506b8042009432b89c0a0b7027c05186fe97ef2b548358bf69f8314843074bf795560f5433b8fc1186925b64b683b917ee3f3656a905b153d2fde5fb905692db3f344b6906e9f771c2c64f496d92da3eea514c615066e03440ac80b692db0ee419b86cb0a8a1b6436b86cf1452184c339887712da085c83287070e123d2c833905f805e00ac334496d87720cdc30988771e3a19cc367896d1e823d0c7a6c3b91de63f246e686cf0dae1b641dc8ef31f9222f440a8f4c9e1723a401f496d8c26035c618864109a616bc28486c912da2632514c3b91de60cdc1ea90711452288c4f78ab31e0e102420a88af11623c2c3d688bd1e0a211c7c6c5a91d6528a644886851f1a1bd44e18a290c0e417a838d071144a27046f050718d0a3e3460789c314523042837d06b15a941b612f825b05aa0c4a835c3b9139228d451989ff066e0f543678fc115823bf46f08ab71592085c7838409116221dc3d687070e123c1428290669f9b337c7e650698bf2015c4c24f73866e10547b95067866e3b3c78e836716172c2c62850658a0a1f0c782506396e6418621c8c10a0bf2e0c4575043876e317419b8ecf042e3d2c1b380d713de3ec48218eb29f9b2b5445f89c9146a111422e8a7b1f9a29440ef868b078e130c5c186070dfd41560eb84c49f9b0cdc1ea867b11763f04332875910ed3f064e48a350c26186c55b8efd15813cee1dc905720be3f04767905520962eb445e8a93148a201c40a8a9b13ce286c19b86cb07aa19dc36c86cf15ce2a5c7e68a950c263c745d58b11081213fc5b986411532034479d5055889a29144f38a1b066e1b2c1ea86cf1f922a5c54a8fcd8d0e3f327e0d05f07723b3c62e8fc12096286c4f3905515253f062268a1b13ce2a4c01d8683209a3f0282fc3b9066e27fc5198a9d089a102c7678c5906ca0f8c1f08bad117a082c0d380a902f20b7c03e88f715ce236c4a2891f05063b640ae505799be415a82ec6771f21416e226904aa0af2f9c54e504f955a3d7c82b83b91d9e2b548278b7ca0b31a1c31286ad0dee165c2c8860ea09f294c0ef86cb146e280c19b844508ba22e47e48a7d15720f1c343814b0dee03242f7904f06c9415e1dc8a37140641563418d50a09b2ee42e985549aa3317401d8ecf0db21b5c7e088bd102a23dc57389271eee07342fb8d5102413f0645c8eb30bee211c2d88f0c9ebf337c56a4bf797ee3f0445e880d17ed3d364808f4d1ebd3f061dc8ef3089a279c50d86cb066e0f543678fc91f822a5a825c40b1da13f0654a8f8d8d0a3f325fbc33713fe28cc54e83b9089a102c5fb836507c60f845d688bd094e05fc0d382df1f192fde1dc8a9d08163c1c564888f066e0d947ff80c9156e1a145fb4fbba09a2eb445e8807102a412c529868b1de60ee451b8a030d96151419b86d90d9e24045738ac311da24cc01f8f5f1572411c5c38acb029a085c7dd83e89ebf2b9c499891b1de60ee419b86131e3a19cc5d5887716223d7c19b836101a2096c0ae81f11f81414e06b8d34a0970ee462e8a3714060cdc36c867b0d9e241c573898f1eee410c565904b0b5e2e44363505181ae1902826d04d08ba29f452983c70d16077c45c84451de60ee451b8a030d961b3c5618fc91572411c37b8acb0bde3c1c827c84d08120bfc25f4fc98dae0cdc78e86731f8a2c7c7e4504d9de60ee451b8a03066e317436b8fb11f8a3acc8218acb209719ec3678ac318622ae4824c685208f18947c25045901a2a72821c2170f860d9c39680cb1ec1410629b903f8ec221c43324fd586923f5281ec96b11e940ee20c90398f92228281bc2d905c6097281ac2b7114140ce28f88930e9940c63df88a0a05f0d141f1502d8e1e08c43b1502b8c9a40a627190278b721492812c6af20473f4c32a50218a6e153a80fc44908962ba280ec61315753cc61048f30a0371c4443b50198c6a)) (q (ReplayFast.packedGroup 6 0x3c042048b81140628dc53e8a9f07720d8c1b2820b01923e3455c8c2101a2294c34581df078e390c55681410c2603a466386690dae14bc7f64f8d9de60ee43438a5318ba3e325c0c4090cde113422e8461066e0ee47798f0706c60d941058b811f6a035c0688b67153227dc4e28a2b145a29345c1868b03be167c3058aa70df6314436590129f0f026c04a8f86970310241dc833706c6082c783844d07aa2d9c54c8ab313ee27145158a2d0d0e3bf45268abd17023f1445d5047911e22aa7f1c6d311753c06337844d08ba111419b8f01140628dc7f183b91de631747c68ab901ae0d9c1058cc51ee242ba7c6ca37140619bc3428aad007614dc2aa855317723e32780c66f089a1174222833707723bcc7808fb5208e22bc44789f71456418406b8c2106ce0f5c1058cc5215e22c43d687d9158e207445d85cf0f153c064578891111e2acc10b88b10f5a1f647804b818d9e2af21ecc96d07b2113422e8445066e0f541dc8b81081230848588a3914fa2a7c529804983be0f1c26382c50882065437f814b0c1a0122858c337077210246108f07089a11748588b67911e2d9a858d05b1532293485881df2167182c37f50b19706007c01089b9136a41760ef83c702952e061dc844d08ba111419b905d1e0e30847f19061111e2e02830ca9914ee41fc526505d8772113422e8445066e1054209905d140628dc7f1868101ae0d9c1058cc5215e41845e750af9d663ec42d78f5b0c81418636586f50df218340e28c091559142e28587f8a0bb11348238445115e223c54c89c520b622c45db850b83ba142a823c3b9066e3f4610b83671dde3a22608c6150d391f3e05c80e487b311344b683b907b21b2c3e78ab9144a270454a8c0f176e3f447838c1115653f4655c88b5881222c23e7c3b9089a1f3c7838fc7208e2b2c1dc833706ca032485088b48f9f1b2c1dc844d08be11742308445066e102420a84130f9e085c1b380c9182e3f8c7e8887d0dea193c2f7860d09e62ab43418f0c9fa30cdc1b380c9200e22d63678ac28f9f10243e783b9107e3f1c4578a3714722b2c7f1810b008a2dd4556803b0d06413447b807d124e253c0e6831302460d8473943d9889a25b41ec89b1012628dc5118c1914350f661dc844d12da0f647838fd1157228944e08a9515661fa4447906111693f461dc8f07089a1174222896d07aa3f1c7e8904714fa2a7c82e8a5303be0f1c26382c50882038c37f86f9200e051430280ff0dd541761dc8f0714063f1c19b836506c622ec064820b200e3f145615047a0d6416c4558c190fd22a627e8c3b91e0e3f1c226845d088a1f3c7e888af1fc729f454f907f14a53f461dc8f07066e0d941b188bb0192082c7e28fd09fb30c9c4354b758c1a2dd27e2c67b0c36199c3328fd90baa3ec21ecc40907b21f3e5018c1713dd142e26288610dfd0f6628588bb07b2104c20a83b9066e1f3c7e28fb11d66242c7f186230c42036c7df88da9f8b174430d86a28f9f111422e844d0812142c7e28bcf0f9d3f165248a7320fe2a5276fc1df09851f3e209845f08c21054204845d11ee245c60b8edf0f9e14dc82e450b91760f6420984150a1619ec30d86650d461a742ea85a51d651f3e5618acb208e2ab2285c8bb07ae104c20a84090772113422f845d08c2111441f83370cf6142c7d888f700fa249c4a781cd06261f3c7c783611f893f467e39007115e2b0a7e3c8911fa13f1612c875b16c23b523e7c367023a082c7ec450b8cf622ec41f881d0b9617442ea8fdb0cd6199407480ef0c2221c430e850b15722ad42dac7d91161142e1dc8fc50a160d9c06486510c9e224444984f30e5e2b2a285c20b042e237c584899b11ea259c3e7850b0b693f1636389871612082c1b381f5019208b4328887910fe22441cd8a7c92db25b47b58a671f8a3f1a853d05907c1425620b8337188240ec84a88be9f8f3f1c45f89db141e105c19b8c412076425636086c316220f8c6a88bad034e2b9a82cc1e705520a0a7e3ca0f214e22fa7e2ca671f8e41647e290b114bd3f164ed8a0f066e1a1c51f86d70776310481d8e0f1f894166365844d14b6299c4ed8a0f082e42bc1dd8a3f0dae1b3c5309059212a297a82cc1df1142299c3e087b114c629948239058a15f42bc858c9db141e1b5c84a50af93b6283c20b8c41114240ec3e38e09213d42b60f5821aa14f105c19b8c41114240ec85383e30f8e05f47cb50ab81a2237a854c5f70b69427e7cb86d31d653dee20b8c4111421b043618ecf1c0e26747bd83372139425e3e0884e9ed725b484b8f6b213d429e20b833718821a4c1f150a58f82211a851c5f7108d428644990069ed7105c19b83b91882228481d83631aa21f1c3d8820b16fa382419b841711723d0c6288f9d120a1a4c7b5509f882e0cdc4ff8a3307723c1c7798c41114238242d98e07133a1f4484d909d87c21e0445e509b9882105c45085b307723824230845f1d661b4c7b68f94a1330ee478e86d70d9e2eac45e509792da337c20b89ff14660ee47838ef31882228445f88bb1c1216cc7598e07103a26743e84eb188be11847798fb51eda1ae47585095988240ec36186c11d65424e35e86bf1d6542463398ffca11f05640a880daa11b186c845c6771869422618284a4a10f077c37c50838c26297a83cc5d90c1d41be166843aa0c741bc573504f8306) (q (ReplayFast.packedGroup 6 0x43de3608b02a1eb3f144e250f38d9e2732878c76701e63b52877c7c1003943b658f8219042243ae06c90e98a0a439e27e8b02a1cb1eb43e090e38eaa2712870c5e30d65437e010801f03a603fc0a050dd801a002c2188350a1b7078437781b311a143663e68423114d435e10c8ca6a1ab1f8c3f0806aa1a708d4386837b01ee237a275c4eb0bb6150a868c5390a762ba2867c433086a01ac2e088aaa19b05a435950cb8c26414633a9050a19318342b950c789c2150a862c60d0dfd430e1608404a17f100415f8406a17706bc37b50b985b607b414050b5861a2132858c3791f1211446b250af9142227c21284230b5641a284fc72d213721cc1b14ec7836a07823c1c48707fd1b4e2d1850689bb21dc34e86a109ba1e0c36985a71d8d424e43e86ae960308445805061884e404e3e688a09fdb1c2419c88769f8b1c0c4068fc50ec13f6e0178fec9f8b203445d85d31fb600bc45e8fc5035a1c0c3e08f43108e35944be872b0ba616a42fc4fed96223e527edc80d0e061f0442385470e553f161708d989f6b21dc1bc83770e1a03b47d1c0f115d53e7620b83649f2b174c7c6c1ad15cd3e261bc82e106f53de630e852f0cd13db6065833b06c93ac63b880430ae12c3656987478e162c32285c60d117e1b2c37a404987b225b4024850b0cde105c7cc8ef313ee28ac84d8eb11f8a1d1a780c013002a00ca285c45f08c2310428587471f6a1ae43458f79143e27ac7b6474787723104704841711423bcc33c87470d0e288c4f78aa321763e523a3c6791882105c45085b30772382477989d71416291c84f8f888cf31a2c3428a488a17105c33788a10f5a0cdc77983b9184219e430686850eda219451189ef1006426c45d404987b2105c7cc874712da0f541ec889b0a1610f482d841708ba111453b8f0100923f6a780c74707aa0f6444d850b087a25b47808f8d156621f485f47478e8e0f541ec889b0a1610f422e84451f463e747218f7914e23fb45234fa38e8e0f541ec889b0a1611742228f9d1c863e8c809504d83be052a809c43d14e629247f6c3c703be131c0a582c51fd93e8e1ea889b1f4610f27f6c19508813e8e4498c41082e22842d983b9066e3b3c1b28e09019219448508629212642e40ef86f90296050c1e38e449f3b0f5444d901308791d1e1ec8417066e0edc610874696eb1b4c5e7474792da0f541ec889b0a1610f43a3867b0cf319e4858474792da416c085804516ea270420b896d11421eb43a3450b87b2105c19b850b1f463ffc226845f08ba11842228fb50d163e727dacc410d72275c5058f6c9f47142c1ec8417089a11742228fa31e0241827d1c50b1fda0f64226845d088a3e8c7cecf79216a2a4a7bcc3b9082e117c23083370cfa3bcc7da8c4111420d9435c86c10c6a18ec43b8f871ef23e743c283e69f470f64226845f08c241347d189e714363db2826c3d9202725b482d860d082e22843d686ff03be26d402287469fdb142c1ec8f01882e25e619b8ffe8e8f1d1c780450b87b2105c4b6850b12f23f147ed868707723fb27edcf9914993f1620b83b71fda1a1485749798cde11344bc8a950d0e1a1433c8a4492f3105c22e844512f2404c1dc86870d0a3bcc4eb8a0b148e426c62088a11c123e268468f9492f3105c19b83b712f2288c4f78ef3213631044508c5d16c622ec7ca820b1f8925e633786850cf125be30e88da8cf30edc3908417107e0cdc7798c41114231745b183650b66082c0659093007625bc45d904d12f21844312867892f30cdc20b83650192310445085b31de6224c32a8f8909e63acc017855292df00ec7ed88170fa226744b789790bf6384a849ca1f13d63acc84f8bce8a170f6420b844d0a160ee450d89e7188222847678e091f2a424c84d8bcea18308245b150bd8a3e224c7c286571106222c09d81270729142e1ec84171136113422e844512da142c43e90bd112a418485fd05b02160edc02290bf215f281476789f7145642bc55350bf8216416c20b860d11421eb437a86ff1c6a1b2c0ee81d71176200c4358321064e01ac28d8e490c9e179c00880e4a17b416c22e844511262704539901320fe01143a390b19de642c23a3d05b0c1a1db42ba87470a3a21bc193806b03ba1bfa285c3d9082e113422e84450a163e34830d0611f330ee47834f8d92da0f6420b83b71fda3e3420b83b71fda0cdc5028ecf06ca27dc5158aa70192401c7cc90bba13642327f6cf0715653e36306905b0dea1bfc0ee81d721020edc20b8337140a0d9406490070ca2221c30886eb0bd6178c7358b6d158d142e4b683d908ba11147c690131fda42d41dc8337082e1114840850b16c60d9410480c9200e1944443874f2172077c26288630dfd42e652590b78d9e423285aca7120fe291a840c021004a195a809d08114e53fb6306905b16ea01140ef86fe9e03416c306876d0ae61bfc43788651e0217a40eb8321064e004c1124f8d92da416c0858045076e0f6420b833716c63b3c1b28209041603240658f8d2162401c8098679866e21dc7f686791f321b3c61a4f99876e289c7cc4fed954a287c4f5870d0cf62d947f6450ba0b6142a858c3b7144627bc55190af8d06426c45d8c411f323f6c84950138c2219427c6c60d0eda15cc5e68f0190de21943a783210bd21c5441e4b8189e619321ecc44d08ba25b419b83d90cde) (ReplayFast.packedGroup 6 0x3c006800b036a007443f888921cb009401190e4a2572c3c5735125843210741b14f6f88c62c3c45e4cc39362200c45e88bb08c63f6c5e34381852e1e92135cc27139506d60da89c51986221413589cd119e23340e083331112003c006806300161b7c37183809be7222c43f8637804a0084007800d00160e0e3098df2870302444c4859b05e6186c3d58ea9138d06d60da8cc3110a09ac4e688cf070226e4222839d001e0034005833310fe222401280230ea61dbc595899884d718dc4de800f001a002c43f888913620094011826b138a1d4c3aa876f0f5a1f5c3f48999138e272c64d870b102e1e1c450889f084622ec1198c9f117a10942d28fda84d706d41ce8637137a0ccc1c191251372114c1bb89b9198618dc4de81b5073a0f3469f826b0ee627044df867d0a061c0c39587ad10d617bc2a7875f1edd44961ce8333068e26ec69f840b140227044db8c21079226d21c1c1b50c6e26f4007800d00160e7419989b1135a1c0c1c189d5068e26ec69f840b089a347c4e088bf175a21dc78e861517550e0e007800b001a06d431b89bd07060e74199887f003e008c2298c6906ee26ac11a89b704e20bfc2528409084238844e54115838a03a4010801f0cde04540a189b487070e74199822d070626e4891c45306ed330e31b89bd001e00340058cc3139a200c68f8993068e2fd44dc4f6f8666114c1bc86631181330e40181b5073a221419989b1135a20bc41688270122271c38581990ec61d8466188d1088a0e044dc8dd5047a0de407b90d09987003c006800b198518de007800d001622141998637139a3dbc417882d104e02444e3870b0902330c4684f6f910a3dbc4674637a24606d41ce800f001a002c199888b10fe22244d889ad004a008c6af89c1224a272c8998755138a18dc4db83cb134e418406b8e0f06ce44c410886c11e7118de4e2839d066618dc43b913722560e74199889d0e4a0d8a89bc723113d18de1999139113e228c3e687cb226e1ca431b8366a26f21c44d889ad0c8a1cbc0c29136a27321c44d889ad0d821b0c319872b0e5e1f3489bc20d1901394e4e2800f001a002c4e387b70e0a227c72991358c6621da899c00f001a002c199887f111226c44d68025004644cc4e287530fae1dbc4e3899919361c2c40b8761046608c443b88bd11763d6c7ca5133801e003400589cb073a1eb4450889f03121b04199913122562662898c39d136226b4007800d00160f2c4d3906101ae31441b382111dce44be43b912d8e4e1902895c33322533c1410b91278c760d9a892c87f001e003400581b5115622bc3d687e90fb243744e289c7078a3c8c4cc5123911621fc890c025004219bc329867313811c8e43b87230c7944563828eaca2271b3c4c441b5801e0034005888b10fe009401081b51be719544ee4d3d9a7a22f269fc87f004a0084445865499871ba47568988836b22146618d3f139a06d47b788cf11a220bc41688551be602427b7c47708fa38fa0daccc31a7e27340da887f115a437423e9112836b06d4444802510fe008c3aa89c51a7e2734661800d0016003c030805f13963dbc1dc83a5136e2754194834708fa11042604f6f866626c44d6801f00460d8c1b282170422086406880d9136e0ca4885877304da26fc11685030e061d9c39585311edd06d669f89cd19860034005800f110a21fc20488ad1396105c4c984771ae2233c46884c3105a06d40484d7b83be131a69fc00f001a002c661888900c2007c0118d7b07720e944db89d50652442c3b9834704da1dbc4df822d048a2714281870319361d8c14d872b1a7e26aa6bdc00d0016003c661888900c2007c0118d7b222a1dbc1948773138a09b44df822d0a061c0c64d87630e5626ac40187ad0f4a0bc414d8347049d4456006800b001e0ccc43f8889004a008c4cc911508120d8c10b89c50eaa1eb488fc7e9223b22844e55115801a002c0078cc31af6266488a83330992071488e89a701ae1a0460483671352085c3b689c4a23b330c006800b001e35ec4cc911b222b003c006800b066621fc44489b1135a009401182ff10be1d544e2821706c60d9c12f840901ae034406c8eef115a272c83088771fda1c1c7b08b0911d6314401f86c10cfa3d1a6bdc00d0016003c661833310fe2224010801f1af627148858999042e0d8c1b3840901ae26d40ef84c3028244541c48108a237077c264510b803e008c8854cc3801e0034005887f137a330c2048421139622b43ec87e9138e27143828333188d44660e081bb0805445e3718b3ca22b008400f81d5037a0502889c885119e2344417882d22231b940484cc3801a002c00789bd076a0ccc6618c21134d330e4de9111139a0ed466189bd110a0ccc010801f222605040748cc90d962344222838906f226e2889c885038a129c22286ef11a1330e00588850042007c0a58147036203a4084838919862342888c00f001a002c1da8333184226d488889d5068e26ec339844d076a0ccc4d889ad06ca0d8c78e83e107c622f445f8bad094a03440f382af05be069c5d586931ecd44461998021003e114c1bc84a701d2443e0e28140a21b0714253510b865209da884c7d70ea9441e417882d0121441607a83af06f1440e3578988a2031c1c3848b08a1ff018400f802304e609dc175832ea1fb0c3412c50fb901a212287ccfc50039))))) (q (q (q (ReplayFast.packedGroup 6 0x18e48bdc9dd22e7420443e864ea2e3105c22e833d136226b44508c411f6622f46858bad1f4a38242d98df397563e5a1c1d17122e60e0c6f9917990f2233a8bbc4cf0b01448620b8dae9be7002c4dc838322e2233c4418e4522421b2c007800d00161b7c4c4861b197e30d46f989b4a2eb186c715517388fe12048995171870626e4010801f001a002c011833511a6111423f848102120e94127837706f208d407a89b7136a0f2c13684b5028145be25986f8a2cb220c4664cff87fe1e942048cfea2bf1ba43564e3f801e018c3c8859c9adb05bc358879f080d18de3b087690e1a2ce21c1c9b9070618dc8af800f001a002c24088030dca234444191211c7e27746b686870d0a269c6df89be9c7f26e41d28dd503ae0cd40cc89b1135a003c006800b0df238fc4d3810501ea035c0e18f890cd2053405b90d09c7f008400f868b137e14dc334876901d208d471f8140a2bf21e486ec4810dca234245ac72d06c61eb445a4e358a6e26fa38fc0d71f3918de4dc88030706066443889b10c3e18743b087630a762baa1c1c9b921ba20cc1c1915f0c6e224c30989c08c6f184431b438393724374417847f05de0be40078833138e0034385871f21c6003c005800d100604543088383111a184c4ee8891003e008c66d89b704e21dd444a86851c690e0e4628382a2bf438c4e3514d88620ffa86ec0911062271c2f590dd070626e4871c33516d90e0e30880250042003c006800b11a221e41c150dd812220c40318061138e17942f589b91366017c23b89bb15b60cf45b68611001e003400586b50c36262269fc2ef0659314e0748cc88713203400e4115801e00340058c53066621fc69f89c1115e102408a89a7036b0eec61041158016003c006811513aa314c1a3806100be21fc457843b11561eb469f89c1036a0074010801f078e077c0a080e90712332426386cb229938fe1e589b6822b0034007800b022a43726f9c9a91647008400f81df0d16050a1f5c6731945045619983a522be0de469f89c116460fac20f84a7022a45aa63dc4ab03021292591c333001e003400581b5003a0e946f9916f1c7e457c1bc80f91a7e2704629887f111226c44d680250046438c423917115ce2c8c4e287550fbe20144e34b23a1c62c8c4d68f6118f5438e007800d001606d400e887f1112009401187ad0f86438a1f5c333001e003400581b5003a0e946f9916f1c7e457c1bc80f922ca0db4629888510fe26c44d68c511aca45c442387ad22e6273446888ad07d60d428b9ce3f22e2457c45e5171801e003400581b5003a22144018813119a27328b7c305161e21326f9c3a50666457c1bb823d06660e948af837901f234fc4e09165136226b43398df322d645b46288d650b9236128b6c5a90b5632e22f8c9b5136226b4010801f038a072c0a1892112461a2c6b28b110be226fa8b5d169094e060c0bf8ca2a2d306240c28ca2a2cf107c2535165a2be003c006800b074a06d400e830b083a12928b1c0d90c7d457e8af89cd1c7e22148b0c44511a1457e007800d0016114c86ed0dd13b1457630a8c2ca1bb314c1b690dd10fe22ba8adc2111eb538fe3658e3f139a22fc007800d0016314c36581b5003a38fc4e68cb51356456c3ef89c50f5a2c8c19989b1135a118c232915d10262b9c4808f6110ee1cb439584d10422237a8aece3f171627328adcc5322af21fc4554e3f874a314c43f8e3f1ca71eb44554e3f9ca607041b68e3f091244ce37180909ca7003c006800b036a00744428333119e200c4248b7710061b2c007800d00162c8c4d889ad1a7e1b7c4e089890c2a19cc333866501f237548684c538016003c00689cb18a6264c1a389b91a7e27040da801d226626c44d68af3113e22844ec81890d821ae42138b111312451c4e68e5322ae1b2c45d88bf102a204c8acc46515cd455e005800f001a314c4c981b522660d1c4dc8af313b234fc4e0889f0d7226248a389cd1362228421381890d822c4444586af0d5a05bc2cb91569ca7003c006800b036a272c199887f11120184012806300461ff43aa8e52a2af003c006800b003a26c44d6809105a2363457391558dae2e8a8a9c9b10c2603d465f83791f123f6c334515181ea04728a7c31d05f9453637d914b85fe17bc427514983be1be437d868b20f1451e4428477228b1b7c46851418f4a26aa89fcb6d138d2c8e007800b001a2c8c4d3913f13aa032c8a0834713760ccc43f83650812105c86fc8af1395314e8998e3a96474504007800d001644fc4ea834713760ccc445887f004a008462989bd0816437c3298b22a1bf0034005800f227e27541a389bb18a626f4205914106661a1c591cb231381314e007800d001644fc4ea83471376222c4d9806100be008400f8063078e077c86f814b02822b6c3438c52a283002c007800d227e27548a089b300be01840318347073a0ed44ec83bb136a437c56d89bb1116008400f81df0d0e0504629c9c101d228a46298cc8a287091423c8390a283002c007800d073a0ed44ec83bb136a4136010801f2099314e6298988a27f0e9407b8d3f138219cc1998379088a34fc4e08619227e273422e846501a202dc320836706ca05ec15a8409163e21fc4d8800f001a002c2d78c51115e24644e586b902bd44fe44288d10d96199a89ec421164544ee22389baa2732c440d58ae6a267) (ReplayFast.packedGroup 6 0x19f476b870f0e1a236c0688b1f06ce1b043618eef84262c4276bc9ad10ee3b5c7ad4ced9176330e331876892a70cd41d28e45136226b4007800d00161eb444f88a10d821ae4361842718a226244a989c90fae271c6618b0f103b20746b24cc3936226b40078063117a22ec23186cb1aca1ab42e2859c92a726c4588897f1c8a254c4238cc318772ee42fc4953936226b48954551874a0cd44d88025001e00340058023046a0ddc64d846313561c543aa87ad0fae227c450801d0852109c406884711761da42d58fda89bb0cd4007800d0016266421584dd138a223c2188ced08622714447811516e622b44e38f290f1222f413c8c3a89bb2714447802500461c0443887550fbe44fa215c3d5001e003400584dd139610c42a88953042e0e9419a849d06ce0d8c0c2842b057233a24abc96711d200fc06b85068aa3002c006800f1396085c1d28335135a0d9c1b18551136a255c79087090e0e2c24068918292af0614005800d001e272c24e89b1135a1eb415c842b12ae381c2d8872f0e121c1c4568b09112203444e04551874a0cd410b836706c606147228919001e003400580d7019627740ad88910aa218446af44dd842e0e9419a83d5093a26c4830836706c610a46e48b1118a223d44a5891912d6391426e80d70196056c2a888711e421cbc3e084d10a0e39cc5bb83129c8b11941bc81ab117d37263e58f05164716bc44f44dd874a085c19a836308520d9c1ea891916461374391c0a902b513761d29061066a0d8c21489b1113e1f2c47a890d06ce137477786730e4513764da89b1004a0084007800d0016277406d8687015a13744c486250c9d2c8e4da83a5042e0cd41b1842908120d9c8308115136226b4010801f001e0034005889d1e4244a478287050e121c1c4ee85af13562c2458880a706f23e242228ae707fe10042e2829703be1a1c04881b70285154619a89ad10ee3fb43838b0901da37220c0c551070627340c089b91a12003c006800b200a19bc89889c516461a1c44989a71abe18443129113197d2c8e4dc8383139a06042a88d09200a44c44e28b23066a003c006800b13821ae44c4868d1a12045403080250042007c006800b00460f2c0ef8141021239140de8613011605bc43b84070d5e1ac4380829d10fa1e643aa5131874a19bc59189bf04a20cd44d889ad0042007c830915313821b04361850322622c448c688eb136a00f40ef855702822ee40749158a2a72c8c4df83a5066a003c006800b0d0e269c07a83790e0614dc6c888b90ec1401659189bf04a20e9419a849d004a0084007800d0016462c4d386831c1e40144e4832922a62714830917b231b26c44d686c101ae0d9c2818c5104223b9c3205153874a0cd408a8061003e0034011876f20ce1f5c13887ad045a22841bb8409088a0ffc178829ca00b0cd41d291531c1e26c44d69005138a46248c689c10d823084588889d198644ae409912aa31b224c8405189884e40e2802c335074a454c70789b1135a1f048308cc310262c3c5738d65162225242d59004a2a711940788378a1eb14042d5854e998726c44d688bb117a211c0d684630bea17dc5894b23801e00340058cc3003a454c8c589a716461dc487a4b23804a007c2b8852d23122c8c33d8668a3170f2c8264b2381d203d459189b4a3130094010800f001a002c30886130c9e27728a9c3a5066a003c006800b0cde1a2c34289a71382308436086c3084e454a661c3a5066a007c007800d0016008c1948773221609c41e5822d18e2269a2a8c1811a120f541c189cd1372007c007800d0016008c66183290aa226a43b982711a9e0be41274cc3866a26c44d68025001e00340058023003a33e44e28cc3137e228c60f889f0852109c4d587ad0f8e1c5462888f50eaa224c4e0880d0cfa375458f8ee72016237a661c00f001a002c00e8cf9138a0094011877118561d422a8c551138a30ac833455184a20e9419a89b11146227c83084290f5a1f2c3db8c5111ea2c444768cc310d617bc381887723120d9c10887292316153c2a886830079462e4d889ad0a6a14c458480b322b30de47c49158a3131c0c4828335135a02b41b0872f09ee2c2411d81f506ee0b741425067804a008c3b78750830309444dc8d09001e003400589cb20ce269c005800d001e272c21883a5066a0f540c051879122009401091818c4a19520c0c00b001a003c4e5849d136226b4457888f112227144e0868101ae30841b382b5042222c43d6918110e2185c30c8f5b183a1cac46f88eb0a0a23d402081810245460606b8681136230b432081890b5e255621588e512a944be30a912ea2e31c9c43b5099911e2712833c3cb1a1210c4010801f0016077c261814108ea0422684c9b907062734010801f13760cf422e917123020e944da81df20ce26dc1e58d090281419e005800d001e272c84c888f138a46044da89cd074a460c22e833d136226b410b867306ce0de41bb8eef01d208bc43b8b230e0e26fc83385031e8e16cc3995099a30226d44e6800f001a002c4e5918303be0034005800f074a117419e8021003e0de407481410796266422e89b1135a342c84c9185881222ba8c1c00b001e00344ee88910d0e41aa8c0c9cd220b117419e9104a2e326ec4dc838322e145fe3e5917d8d82227a8b8c9cd074a45c231cc66f004a0084007800d0016)) (q (ReplayFast.packedGroup 6 0x1eb48a54bc18cde19ec8c589b48d2f0ed4007800b001a447c2048421083a107c20589cb20e2271c3858bc1003a201434b876297831fa48334697801e002c00689c70e16264c0c089b1135a017c3b09191231e001c0f781ed0f123c443c788770f5a31442e6906712e6359400e858103321a3c34b817519be2f044e6518f84a206041b6918f232724d411f519183020454030800d05a20b8414e88bd0f0627328c7c9b112662c4485c8f10a23f003c005800d04a21c840c0836d135a0094011911f0f5a1d543a890670e021c543b8801d138e26fc3da88050ec21d8c298918d230a08fc49a892d11b6086c19d8362a30b0b848c24ee5936226b447a8c51120a25cc85c878f0b02237c19d8ee4a31b07bc0f28362a30b0b54252511f801e002c006825103020db44d8801f0046447c00e88a1139641c44e388050e16211c42487870f121d8c17f8305061607b4116823f04da24dc2d083c9128223d44d38c5d21713ef638a8fbca23f003c006800b223e419a8c1c34122f7186443b51738b8e17ea8b0c4f5160545662818c1d10e21902884c025004644226b6c115106220cc6b68090a1cb003c006800b21c9454e0e28c4ca27f1aa43d350e58f621f0487289ab0e2a2712888c6e3222144ee35c88a2a263185435c863ea2571d7c3324ecd883a3b32894c44f047a0dda889c48907fd437e20e836321b30abc252509981a202da682c3351a09420620490d89f970cd41cf8c7e9f530a5c2034f29925e086a63bc2f10f4926e614b8489080d18be35c8c2684d71084252420f853a10120c0cf29138226e413589b5066a06044de839f0c5e1a2c4df8eef1f02083c2278b770956072c491892511da31da7c0c335073e114407c8378841f06044de89b9073e0cd479489c1001e0034005867304d626d4317868b1dde26fc30989b1135a083c4758ae70a66199433485c901ee153c2aa850309fe13d401e89c51f020d8c20484211e5e272a7c0c9b1135a3c6e1098f80841f06044de89b9073e0cd479489c10ce609ac4da862f0d163bbc4df8613136226b463b88e911da359429986650cd2172407b854f09fe13d447a88db083a083c1b14eef883e3c6a63bc6730c2626c4007800d001631dc2048421083a272c58884ff0c8203441b088af1f96426263bc67306ca0d8c06889b1135a3bbc46d820b041e00f463b4eef936213d42978cb90a9e154c2d58eef007934ee36b85330cc931de588916d1f5118be794800f001a002c4dc826b136a0cd40c089bd073e008400f8c7710fa220c3179081139a114c69d50818dbe45844dc826b136a0cd40c089bd073e008400f800f001a002c69dc37901d2050c0e284a70812108486f4c77830209ac4da8d3b079a42041288f29138219cc30989b904d626d419a8181137a0e7c4d889ad0042007c0058c772252050c074810922263e241bd8669033210241b2836301a207948685129830226f44dc800f001a002c0e28c4f2252264a627c39f088e313a894c26b136a07540e28f291382184c4dc8181137a0e7c08a806100be003400588af0812129c2228453139a44a40ba84072256234c17a809110620a72895c025003e1b2c37886650a5a15b471a51298dbe22ac35686f511a6177c71f4c77830226f44dc839f1e522704339861304d626d419a89b1135a018402f8021003e003c006800b1396110c210836506c6036406891130286071425384ad18ee113c22888d716e22b9c6b28b1112921b0418887c7114d444e4dc8335030226f41cf8115001e003400580e9021206dc1bc81bd088e43662008992a103003c006800b137209ac4da8335030226f41cf811500c2017c010801f10f242044e2888f1396110c21090d9028603a408481b706f206f4200913aa1b309ac4da8181137a26e41cf811500be003c006800b038a07542538445088e114c4c989cd080245140ba4fcb936226b465c87331f961cba840c9b91e522704835c3351d15401629b8c350a9e1b2c2f786f49e5309ac4da8ed78d0e128269dc021003e002c0a3814b03620422250c025004245ca135c67b137209ac005800f001a06044de839f066a12844e584dd13ba03d421089b1135a3db41b18e0f06f23e241bd845103ca34ec43e8611210219a465f86851f2a26fc7bc88da9a7726c44d680250042195432788930d0a27144df82191ef2236c46f8ae711ea14cc87a44a1830226f44dc839f1a763b5c44889c101ae1a0479484a122a13ca64dc8335030226f41cf8b2c9daf06044de89b9073e461469dc335136226b4007800d001630844ee88912102357c33786850c2226fc07a8f6d06c60de47c4837b0cd23de465f81e51a13236c7ca4ced87de1aba135c26b198a27024a9c45316f909ae007800d001626e419a8181137a0e7c4d889ad004a00841358989230e18944e5864f0caa10843378685112626fc4e280f5114e43641b18f6d1c1e0dec7bc87cb03ca2c0a135c9b922ea1b2c879800f001a002c0858181137a09ac2a8c63100c2017c448906b1abe22bc44191650876436c46886fb0912122c2ef809089bb1084610442b85ea101a1c1c67f1a7506064dc8383139a3424007800d001606044cc842b138a13744e585511126270443e887b074a0cd44d889ad004a008c72289530ea208d41bd83771936118c4d58ced1006208440687a515ce272413c876d137e) (q (ReplayFast.packedGroup 6 0xed421084a5061a26dc3b889bf001e003400582551126270433e8301003a223c4e58421076a129418689b7094e071418581810042007c309916b0a6e19a4074854b136a0f240a0454b84aa224c4e08613001e0034005867d076a223c4e589b1135a035c26e8c3101de190419c86c122c10c0612a88931382003c006800b111e272c43c8181022a26c40128023232a184c339854b137a1084884875120ce1db44cc89bf0a6e30d433481ab01d23dec1cd8397088a0f4c25284a722d6042c18383010be2072c2a7892309fe2c427bdc00f0016003443d822d04920be43b382f10e1645022a5c54b001e0034005919f1332095444989c1232a20fc44789cb030226c4222847d08e227347bd89ba8a97003c005800d04aa467c4cc8893138219cc8ca861310f2060408a907f137e14dc33480e9072a0e6c1e3822d04920bac4d387670a9621cc7ff507f84aa003c006800b111e272c0308025003e008c306876d0ade1d442a187ad0fae023c83f5195801e003400583b5077227648cf89b6a323269c4c4918f81ae44c288ec48711a94426005800d001e095444789cb220f1eb457950e588e238ec4dd507f853a41c64508ee5801600340078255111e272c08a8409082e0ffc4c94e35891a123c0484dfd878e040a64fc2f70491325e17c82488d2f0f1c0ef84be8b9b06dc081454b8812060408a800f001a002c83f84c5134e071401d812302420d84074825b045a0e6a12ac00f001a002c34b89990772060408a8025003e008c12a89bd0b9a00741868c970f5a1d543a8870111021c543bd89c7100a21343b087630bde14b4116856d0a960e4c1cd813307a5325e007800d00161a5c4cc8255137a173400e830d192e212440289ab20e2447264bc255137a003c006800b0d2e26642e6801d061a10844e59071231d173612a89bd001e003400580250046325c3aa87ad0fd2173264bc00f001a002c34b899907721c0412a89bd030226c44d68c9f139a325c2228487091a123c4dd80910816316419b83e30b8a0f8425384a5041621dc05a819b05a618745744c9f8e2a271c3808255137a003c006800b0d2e26644d889ad102e22f445d8c9f1936115c32e85d30a723b546f8c33b10ed325e4408181022a003446788d1220e20bc0df82490735173657989ca8a97060422288bd139a121c4dd840b192e316212ac00f001a002c34b8999004a008c12a89c90a9640b46fe87010e2a1d843b189c70b9a1d443b68e348b9b003c006800b0f5a1fa44e5889f1142105c3c384270852173426a8df09bfb003c006800b0d2e26642a5902d04aa272401280230eaa1d4c88487ad0fd21db44e389cb137e1c2c44f88a1082e1d843b18787084e10a429885351be31694772454b84aa27240c088030a9644244e38817139a18e644b91968a97200c0c088810e2a271c40b919884ab46448cd8255001e0034005869713320ee401280230a961da43b0870110e61c2c3aa89ab0f5a41c442489cb04a6227c31c83668a9709548ca852d0cde009400f800f001a002c2f7854b0ada26a212ad191233606046fe847d0016464408a82550e021d8c116839307360f1c7258c0684ab09546fe800f001a002c34b8999205a060423e9191022a009401187550f5a21241818e3b139641c44e3888d0e16439212acdfd001e0034005869713320ee4816818108fa464408a805f132637c442482ff06120c0c12a888d21ca1c2c4d590711396228420484c5080223440eb86a702e943963088181022a26c44d6800b0ec21d8c43b822d06760e4c1cd83c7020606648684255a05a060408a89ad001e003400587010e2a1d843b189c7045a09543c4878707260e6c85c84d5078e03a44a088df134e032c08f4df1801e003400587ad21ca37c44e55195801e0034005869713320ee40128023108e21343d690e50eaa272c3808763115a094c88fc409086235644dd4dfd801e00340058697133220fc24e818106da26c44d68025004627344068f6b16fa22ec0d68dfd223e119c42389610f5a01f43aa85d30e021d826fec00f001a002c34b8999004a008c17083030ec621243808dfca32320fc006800b001e127434b8999030200940118881112e1d544e687ad101a211c7b5880d223e0c0c424511f83020db44d889ad117a2ee45e0c8bb035a2fba34bc181004a003c006800b00461a5c4ec83c5233e00748c88771137e2f0429b8e2d13561c543aa87ad223e220c6af511f83020f1400f8023232a09b4116919b0ed12f060c0800d001e002c34b89d9078a467c00e8bc123221dc44e0911f1a1f27044df8021003e1a34309853703be343c334511f801a002c007869713b22f048cf801d03020f14010801f233a26d40a380e9223e184c71a8668a33b003c006800b0d2e27648cf801d178206041e2806301ae447c4df86130a6e30d471686690d9626ac07490712286272c8988989233a220c35685970c1e02448d0c1d70ded467e0c083c50ede442a8cec00d001e002c34b89d91782035c0c083c5223e26fc8c8919b233a1eb487288ab139546760c083c5003e008c8ca826d045a1d8c423876910e2151c320519b8302200c4069199939a465e23e88cea32b060408a82ff04c62124609880d08fa27328c8c025003e008c3a8875304ee1eb438a82ff231f271c8a5c8051091447e012801f00461dc43a882770aea) (ReplayFast.packedGroup 6 0x420458588cea1030604030800d011e17742ec88d50f4e121c14d4ee9937a003c006800b00422fcc00e90ff13323ba4012801f0ade17bc40690b49dd3003c006800b17e6007412a8ee913893b9612a89c50302009400f800f001a002c44b89cd101a2f2429b90b50a5a26a42f7856e9c6b0bfc2524b0b9c6a06024dac0211abe27044de854b04aa271400f80230a062c2c4db827304ee0bfc3818c1d16be084410c906701ae0d844da8ee521012fce8b08d5f1382184c8a089bf0a6e2fca8a0cd5f1382184c8b080212282462e2968bf2a283009400f914097e709544e28181022a19a45e180e917e54586006800b001e00846af89c10302009400f8883112e27343099161231626a42b7852d0a86395433285e10d9e1ab44c4518b84aa27146af89c10a9600844de801f00462c2c29b89b7178608b4139516184aa27142f7860d137e140c81051418c1a15ba899c025003e003c306856f10ca17a42a151098d9e199a7bdcbb90bf500862a58255138a357c4e089bd135a00844e48f7b136e1dcc4df85030e061cac5af82b70422419c06880d701b244242d685b309f2155c584911191d200f2884c9b1135a2c4462888eb161200f46485067936226b4320864510ea3b9c2d98eef18a13dee12a89c5136226b410b8b0b19d23e7c28284fd1e8e0cec19c8b0911be255c1b5841d083e23d24abc255138a13f42828217136226b406b89571eaa0acc12f4f4784aa271410b89b1135a0d9c76680d71ea92c2e12a89c5042e26c44d6850316be3d1c782887110e61c2438385b30c823bbc7668b0a8043095441f8777107e152c007800b1abe270412a8181022a0184012801f00461dd40108f7b07160e4c136889705fe0cbc4e6808f011620342a18103109a17bc6f3c68b0ad90e2e12a89c50e060604116838f0ec6366440189cd11aa1b2c6294021907e09544e289bd03020184010801f00461114833826d045a0e2c6cc89cd090e26ec19b840b1842129c4da81c51bcd425624388ce9abf003c005800d1dae269c12a89c50c6226f42a589b1212a272c2108c851356357c22284a7039244244e68c2715e62e84830910f8f963e5a884c181112e123c24680912222440e41888cc9abf003c006800b04aa27144d38181022a357c4e68897072a0e4c725822d11aa200c879c7030ec5357e006800b001e18c412a89c5030204544d88c2715e641843e584a10d0a26fc87989891f2e18945908d5f01d221e41ca50f3936226b430d8ba10d7e34ec22a90e588ae2c4a84ac00f001a002c76b8181022a00940108891230e262432a861b110642541ca80e91c96199c2a890f2a12b002c007800d230e26240c08445174227342478551091a44ca687c4212319152e687800b001e00342a589dd077226dc1dd89b50d0e462a840c181022a0e5407486131a21325e0068c96a0ff17ac048507190521e8a7bdc255138a060408a8391072a08b444b8d9913993b960c08021003e11141c5910f09513b4630986688a97152c687c3b51379152e318839d001e003400583850776269a1c2d04d0d16343a180c68b2099095612a8893138219cc1c2800f001a002c12a888f1396224c4e0811500be152c0468301131205d435c8c412102228a180c2550a96023c180887d1ceb165c36e86ac99ff1c34621c70f11bd26ce35685f18bd61e8a180c385001e00340058255111e272c180801d00c2271c14e87b120e1152e12a800f001a002c44789cb060200744d989cd2312152c4ec85f1045a224c4e089b1135a310c36186c1162233fc04882d1101a2df43b48f95117533fe005800f001a095444989c1111e272c35c8989139a0e14180887d10f2060408a86e10d5e05bc0db89bb072a0f144b64c43801a003c005854b13b217c41c28255111e272c44989c110f2060408a8c411146264c2048ee508020bc40488d7f02de46424d9c00d001e002c12a888f13960c0400e854b13b217c41c28893138221e443d8181022a26cc60f8c411356264c67f8c43012235fc61889a69887002c007800d04aa223c4e58301003a26cc6208993183e26ac1c288790302017c4188e3f11aa39d46214cff90660bc467f454b801e00340058255111e272c2a589cd1366309a71fc8310dce23524d9c5f1070a095444989c100160034007888f139621f443c8181022a009401186b913121b7c46a89b30d5e1ab417c85e5036e38fc1ca875104ca09222a5c06100be0954447849d088617c41c2800f001a002c4e58301003a224c4e08115136226b4012802315e6309c8c487ad0f8e1b0c35c875118a226242a58457089a11544c98d6508020ffc2e2816f05e202422f8c3850016095444989c110f2060408a839b072603a43398cc70d9617c40818d6d826604b437c4adb833e068445f49b384aa21e41c288d510fa26cc030805f001e018c35786ad15b617946b6859c8be3003c006800b04aa224c4e08673111e272c43e818101fe06dc4d380d72262440a1c2c445001e00340058255111e272c180801d0be23dec4de83b508420e147688998870b01848338181003e008c87f838504e1419e176832e9ef7008c01285f10ea21eb4007800d0016095444789cb21ca06022f8c445001e00340058255111e272c180801d112627040c089b1135a152c4ec847d08e2273484a89ba8a97003c006800b04aa223c4e58301003a)))) (q (q (ReplayFast.packedGroup 6 0x1414472898d225e1b221c2c0d704aa27144d888750c82141428184fd161623a462880410392048a180c41d04320daa048c255138a003c006800b0302007c01283c9134e094401089bd0e06152c1b689b1135a128434289bf0a6e2f0c3b082e3012226248c389cb08423db48c6823f126a24e446d861d1ef22dc461a81ab00f90246006800b001e26f40c0836d136226b430d8b65186a1b2c36786d1139a24042a889371396343c11f4025801e003400580250122269a012c00f001a002c0128ed713b902460108091003d0456074839a8123042c1e9406381e61b44663402584aa2714007800d0016266401089bd0e06152c7908217004a3e7c5af85b109fa255c5858f46804b09544e2821719d23e7c1b583670572107c01240618076324202fc4250d7e228a012c255138a26c42d884fd16163142010c00f001a002c00f8181078a0f1c4d38021139a017c012898880bf060423e889700be1ba4468405f830211f444b800b022a040c031839a804b060423e889704aa2714381861b1fda21dc19d805f0cce03cc012405f830211f444b86cb11a100960c08115136226b400686670cca03a4868839b05a20922010c255138a003c006800b003e06041e389a7136226b401288bf11760b9401089890c3644247f6866501e603bc868402184aa2714007800d0016007c0c0849d078e269c1e28999042e1c0c2a58f211ee200947cf85b11362008402f80f315b636443358cc7023a14e428380d320790096007800d0016007c0c0854b078a0f1c4d3849d0dae1b3c36c8989004309544e2800f001a002c38189991e42085c0c0836d136226b4010805f004a1d8c45e823317dd0096406802480bf09544e2800f001a002c15c906106d6272c06b904c804b26c44d6882315ce256440b8255138a085c7cf85b11dba1f4c011c42901a60daa010c8b7001e00340058255138a26644d889ad009231747798edd1179007e12a89c50302017c007800d001600840128897139a1c0c00f844508e211ec4dd8173066e22fc43b86cb0c26197c88789dc803f003c005800d0302009412a89c510f2225c4e680210a96007c011809113960c044db8061003a3664406822d04da0bfc7298848860309544e2821719d21eb488f88ac81230c04007800b001a06040128255138a225c4e6888100423f144e48061133233a41c287ad01d202441c8406184aa271400f802300c20ca44df8ee904d90e160c08025112e273412a89c51ee2152c1288ce9070a1de43d68255138a085c7e289c90e061d8c12c880305fe31da1c2c025030209544e2854b140a225c4e68021093a0db44d889ad04660e143af8bc111790e160c08897139a26c44d686690cd618741c54301801e002c0068181004a09544e28879112e273444080210a9626c44d691911332085c6748f9f0f5a02441c880e9060222ac4e58385137e14dc6c88bf30cd21b5c1c5c6d90c3e3b521c2c7ad030209544e28897139a3f1489989c8860309544e282170e06003c006800b1b321d8c12c8ee51392200c17f8d4f13510246006822d0a16326c4e340258042060408a8301139a11f41c9802500c7325c467402584aa2714007800b001a045401081810602273423e838500c200743818393045a0e541ec889b178614b4012876280c31dcc8854025900609540c0824500c2009400f800f001a018c005883f0716201440089dd135623540df8091210215b43448e4a860309544e283d9070a0084007800d00160c048c8877321f10c06007800d00160c044cc4c778c1a21aa285cc7704910c061c28021060200842a58255138a060408a800f001a002c285899308e22e6c1c9822d042e096417f81031e0f075c263450b87b209544e2854b14090f661c280210a9609544e2800f001a002c4e5907f139a3c1c8a089a722e226ec19b919113323dac10b83d90a160d9c34280d71381464612a89c5003e003c006800b004609cc885822d232145c6010907f139a45040c08b9b13d206dc8b851919b320072783c02120fe3c1c4e6518b96fa007283fc181022a11f4603907f037e0e52783c0210a96450412a89c5001a002c0078181022a45c423d81d70726130c26384090862098c4dd8f07133145c6007800b001a269c12a89c500420e142a5818123161a144e081030c26035c5cd864113760cdc8b88366a31700840058385030204548c8918b030211e404891958c061bd28c8c6cb174e060408a800b2317040c1ca5141870a0c04010507f8302045423e8c070726233c17c907ea09b461c4ee4385a09a00841c29140a2c305cc3575141a09a270412a89c5137e140c007800d0016184c32080d7134d31de17c8c76a1ff1ae431e504d804243fc343904ca1ff003c006800b134e43fc07481031c9606dc0108181221e301c4e6510f801e00340059109170e2622884c61b221143fe007800d001618c42a58255138a00840c0811513622e6c1ca89bb088a11f462e89cd174226248c389cb20c2105c451910f1c753ba61168bc49dcb2f0c2a4825a9abf0bfc4344bf389ee1c1c3974b0b935a0cec4dac33916110086007800d001626f40108bf3003a43fc4cc8ee5161626d44df4b0b937a003c006800b00422fcc00e90ff13323b946af89c11dd22734309918b001e0034005801d061a09544e28025003e15bc2f7884f216a1eb43d788031356) (ReplayFast.packedGroup 6 0x7d411888de850b10a46de836a83eb274404988f518a2237c4828339050a07d2633c70118cd33ee38d871d130602943cb888710f61c044e880a1013a024c040807f0106227c396872b19d2086410884f30b5e2844136822d0ece13345848c510d861afc5128e9d0caa02ec3574cad945a1c04518876519591e5e67d8a3d1a6628b436580a301423f1451a88bb117e2f3c401881714621e5c43551bf911222041e283948f2f1114444870113a2024c3d68797113e2284395872d0812062415a85af07fe3acc50c4d33947a1b2c45d87151a6543fe05180a100ba471c39b873910d133ee82d8cfb21fe28843d6889f23a61a145124cfb99f643fe365808100fe020c33b91d099f743fc443887b144233ec8e98a251a071a143264cfba1fe33ec51a91cf14421db45168d03113d33ee443887b237e19345128cfb23a7020403f80830d721b7c74e51bf8d96020403f80830cde46fc51091d18dbe349474e4cfb983e28c438a8cfaa37f020403f8083237e28b438a8a310dbe1a1474e8a250d72307a8dfc08100fe020c3e0889f0dbe1a148df8e9ca1ff139c279870100ba43fc516852523a228d48e7877319ce28428e8c4f30e02341a87fc4e709e61b2c051809d010201fc04187371caa1b7c74e861b2116288428f8573144a19bc87f51cf8146028443751cd8d72227a8e5c4e70a5147260b886b29a07028c05087ad0f6e340a8e3c4e70a4947162738ed6a3871b3c74e51c18d7230b267bc335066e33dc50a40c18186030444651bf8d7228928dec42106c93b463398ed09f7f0ce47df51bb8296052405c8108a3730f0c01d811e9a6b0ee469a51b3842e46ca8dbccdf146946d64118b7996f21da28d9c72f10e60d9a863c573218e15d28d8c54309da13a43d151af80fa46b649c823ea3572f0c29b8a211b321dcc51a51a98f4617a427851a7882229b28d2c32910cd468e21c8afca33f1ebc3c3502795c6409a8ceca6d1522352c545519b85321ea28ccc34d069e27528cbc489052e20cc46a919191021e92643c2d7190d461e44f88a30f8e106c62850f1a07e1994335882110e2187430f90f0a2e30adc1ae805718a221dc4cf872503d61f443888b08a2b318b431589d49dc718847715141831605d2743c34310ed1a8e351869b034a05f47435133915e22ac21a8bb6a25f183434286f4992b1f2c64a511f882e109c233891118a1443e24088d0a21728540098011002a2752876c7170e322752870c32910dd435645e8bad15b60b6457350cf953e2a3c6ba8a7ca10319f48ac507fa3060cfc46f506780ae267c3e8504d8e4a426a81ec62521c22e1a801ca0d0026005400889a69f1b0cd41cf83769e8f222c4418393072e06f408144eb8aea13ac2b84f3986162c4a78bc4cd2005002e00590ce9e03002c7804b8d80162e3277ec00b21a93b860058ee08927002c2494ee980163c5a772c00b1df939c60058e709cdb002c7364e7b801639ea043c00b010d39ae0058e6a810b002c0424033801600ca719c00b1c6502260058088806b002c01a4037801600da3fcc00b0ff12f460058bd09bc3002c6f048fd801623f25dbc00b176d30660058c189817002c6054b8380162e0a606c00b18192d560058b5480d7002c0354b1980162c6257ec00b15f92c6e0058b1a9d2b184c66a4c2fa0b6184c3398c2f0146027c040807f01061a2c50680d719761bec2a58e9d0d9603bc74a86649977028c04f8cba9d2b035c2a2861b185e27440498c2d0d6e1aec32084cd1d2a102445788b1111e1eb451689b716b93a564e8809306ca0dac19c89b71d31353e8768ca29603222c43f898322ae1eb46a789a31602007464886551ac222ba580cd4f13462c0443f88af0016222c43f91571a9e3b5c32a89a913063a540ca801d15fa343a76bc5c10a493a56445887f0fde358429286549c971eb463b4d4f9c961a146a74e4b8016455c4c18b8d111621fc3288195115d353e4d491570fd200743ef8d0f9c5a26aa684cc910ca9325e4068b1c992313cc63bc7030e552c060058721107e455c445887f006a021c0188983115e10241668c771dc22bf458d822913b20cbc0ca8993160219547cc856104e2266263bc2cd111621fc3fd84950a36193432a868901c92f063448142961716e42cd432f858a0cba580c88b10fe1944204833301920ed41b249cd831e05ca4e4c7c116b9271e15e829a938b064426249c1874a33c24dfc5c91f1926f60058e9493771b6422b88c0914f108445349b78a0a13f458049ad85c23422250cb710a72161426f42158e0608542508957135926c633485d30ccd12865ae89ed094126b676a8ae704b20acc588495784663d143b1455181e6199c0d0811c8a97199c8a9811c842b0854250c20d16050f663098641042e0e1427e836706d621cc19d91690e5a237c15c88f48717002c01a803306660cd419b89d51326225c6ab438584220ce41b3401f88fa003e1e28390801b0cdc754400b803e19cc005800f001a277400f866f094109563e6818188462282048c6cf1969009642986fa80432244446401f803e152c12a89c50302003c006800b004226f401282510792269c04889c101ae0c041c283670016003c0068181003e009401089bd0792269c04889c104aa27142a5825101ae0c041c28eef09ba1c0c4d889ad04223ce41c590670e550e2e12a89c51362)) (q (ReplayFast.packedGroup 6 0x416c3458a210cde128c51c8d011461349e2518a390146027c8e986fa94630284051886b0f5a184c6bc8a2d0fae28c45b6863f06b62292680ca0d20b61a2c6804c31a26e1422508c89711a211f45084a0d8146027c50686fa9423121c6934a0d942228f45068675094628e48e98c309423416c31880a30142027c81c8a350df61b2c45d880310d621b43d6868d0ee61db45088ce9145941ee2228bfaa073283433a8613094628e46508ba513a2028c04f80931862462436186c116221bec57386cb102a22ea7cec1fd080d3d8e439853920fd36b640a8dac9eab241c4ca86da9e1319d406b812299ef108c81c4cf5856e32ee06b836a994303cc36c8666993f015c588898515ce30ec643884c98c7175c7b14b2f8c5a2cba630c455177d30be0f788769747104445047658b92175c42346c7a25a33722c3c5990d59128e051809f20b61bec33786cb18c230bc51e84a3073a0eec506868b0d0e288451287ad013e027466380e9028203248408f091459128e2518c2f147a3184051809f0df61b2c78444a3945a028c04f86fb185e020c03f86eb094622bc204868f147a31843d686cb20b6318c51286870d0a18945068a21213e3db433790150f5a226c4e880930eca084410c877d0fb2236c46f8a3512ee2e8c2c386c706ca21d445d8551102a2b9a363c98b144a024c06480d30caa23d436384f32151318e30980a3013e1bec365905b0cde199c25188af081231843d68d790c2619bc4e8809314421a2c50680ef01ae30c4320836b070a13f44db821711b6060c4758c1b8082048a251cc2f147a318482d84a30fb2306a622c33506ed30e662284a4986f0c342564c2f80fe02040418cbb1d3a186c051809f0df61b2c82d866f185e1a1461b4c2f80fe02040418cbb1d3a186c051809f0df61b2c82d866f1872289482d8c2f0d19318663080a3013e1bec365905b0cde020403f8083115632ec4488e9d0c3628946178c3698c328f4051809f0df61b2c0508ce51837028c04f86fb0d9646da50cc83b0f49260e00c80e489db1c2c3c4405d8a6e2f2202dc3bb1842035c5eb405998c228b402d8a250e02274404986730c262dc402c8a2116be30742818537186a0adc65c86410ec21d9c33490f5030e0b8c89c4059810613b4630805b00ba472c051809d0ade15b402c80e900b6289433986130cce1b2c83d44ed89da150a02ccc61145a22244408059073a318c1cb8395045a080464f8773146a366451e8cf518350166650898300b228e4630887b0f5a22cc2048a2d00b62894309888911021c044e8809319ee1cbc6ac89c106d6141427e8a191fda285406c80d111be10c41cd88f5143a111468bc2b3094933de6308a2d00b6289433986130e52190406b868b1419260e6308a2d00b62894339888911021c044e880930e562d743b2871d0e36260c0528cf7073628546a789b7066a18ec0c4836499ef318451687650e3a1c6c4c180a5088a016c512867318c228b44e880931a9e26dc31d818922d60d9467b8a1c99431c046308a2d00b62894339805914722224440887b13a2024c040822d04021d8c124824f0ee609948d58a35072a28f468b844508fa1c6c50e898322d602946508cfb96ba26dc3954ca18f5a210c459840909491e561cd82650729016e02d84f318c228b402c8a3910f61c0467088aa80b733ec03f808101061e5474e8c61145a221c43d864d0cde1954650805b0e3a1c6c4c1822901be283405c888911021c04050809d0d0a288429b861b0ece19946c4822d0d9e2854138839b072e28f423e83d299f73184516887b00b228e444386550c9a32843428775195b1f64455479590f6016451c8c61110e1954516864d19421c7438d898301761acc3ca88aa98c3020c38a87171462016451c887b014602746308cad146a150c7168a210ade1ce44554cad814602843f4886e98cf14dc3b0880310d5318602c8a390e6a1e5e43d88aa83eb05c420240598146027c3cb86f70f2e221c43d808100fe020c02e866f03ea1c5438b87190b3a260c3568e9d00b228346338a2501be318432a4c678c361c5451886b90c7e2db41ad913a80b301fc0408083110e1e5c02e81f50e2a1c5c2ce86ad1d3a186c38c898300b60a74518866f1136222443d8059231e28945b68c610caa02ec19a8337142a2864203840508e2110a630c71514621c0428f8a210a6e38b43b08a35100643fa0fac66f00b628b4656871d0e36260c05281f5073a08a46308cfb144a45fc6334dbd866e3e72633d0611b7a035c8308dbd01b2184c4e8809321ce140c27e89b718ce3d5450850e781b21c044e880930e561cbc3e091709b7b184c4e88093070a328c32086c30d82439a67dc083010201fc02d8cad0e3a08a4630871b13061e5c443887b0e02195405d80b9170e3a7430d8877066e33ec50c4d338d7a227a67dc66f11122204380861b10ee0cd450a8cfb0ece199411686cf0736121c51e4cfb8a6e1a145104c61945a1c0405180a1013a017427991c70e561cbc2b087ad0f82085c51a8a1118c221a2633c7010146028404e89c90e5a2d7c51a87ad14421dcc2b78cb710d107d6516871b0e3a260c052877d1112221c440887b0e02020402d822919f61f043e587cd146a319c50882490772281410b872f12ae13cc14281f5099a13f43b38a25046a195450a80b9072d07d604988f513a2) (q (ReplayFast.packedGroup 6 0x220c8b288cf03821b8c23f8012a51711341f0528984861dea943c42f085a01aa942c87d110e1d5429088b3250710d4940c43300d549fe45788ab086a2e3293ec57b162549ee2388392a4f314dc3678aa49a2f0ae468b50d9856a436293bc829105600428d1d1a30e361c744cc51a38f461ea417a88291f25439e06f90e680b301648d1513380b244ca4dec0591379002e02c800a9e0301647804b8d80b22e3277ec0591df93b8602c8ee0a0e70164839449380b2124a772c0591dc939c602c8e709cdb01647364e7b80b239ea735c0591cd5004e02c801280230164008401580b200523fcc0590ff12f4602c8bd09bc301646f048fd80b223f26b0c0591ac12ede02c8bb69833016460c4c0b80b2302a5c1c0591705303602c8c0c96ab01645aa404580b20112023c059008d01ae02c806a9633016458c4afd80b22bf258dc059163549d630b861915d549ce02c887f07fe1004148816900d549c61b183670e5e06142d888f4a4df08645ae82b906c5344633b8d10a4db0b2411443b387663db2935c8db16220ce47665269919e47941cd526795ae114c54e5265990621cc1bd526391063e12930c3ab1fd5242e4858922819f25f44bf89811aca2c4411c80cf11bd497e2238feaa4bb016457e87a4a4b70164315806b24b31634356525780b210d421983ef00d616443584f9380b200547c9525589120ffc17a88d48eaf07043ab52538ca219543428524a4a31ea43d182f50535493e02c8013002200544c952458f4649143d3524d9102231c3d1524b888e49261d58d12a48f01644138e6b0f4e233c922c71d24870bcc14d52418036165414e414f80b2164403581630d5d02de58888db019e053c05b5203836e480a91fc19103c148d60e09234a47b11145d7523b83161bea91cc87f02d2101291bc2910f49479e3b991e6a46b06e43575233834e0fa2918c42306161292917c1df0df948b685c890518a13fae208833d171e2e8c81d8bb107c60f842d9817d0f6231448c281ed1fd51c8e350869b034e1c8a915c77310dd48a6021856ca44f21fc43c8cc10735489619384c8a44708b487952218e0a307290fc05910ca182c5c188b0a43b21fc43c81bf03820e5290dc2bb0655486602c86f103ba23f44355217848a304a90ac445098d484e2f38bbca29f07dc8a7822aa4230b241ff520f98a22414140520d8db222fc0d4866ca41714dc5e352099512085c52c520790fa1ab2902ca8d0f822a22901c0bf02e548063e091ff984e2a628fecc27153947ee02c80111e012c1630b8211160947e61228392a3ef016443f887b052e2f428fac29123e7065422151f1891a47be41988cea3db0bec41c51eb80b2004c00a8011139547a60218276a3cf010c13a51e585f23ba602c8ee8a23f108488f519f8f8233a27b5c2511ed5414e1db90529aab0e8c6aa50d78f76435a41bc059031a01aa41ac835011e20da83fc87320fd447e214911e80930944024405b8d02016a868c02f21a13b560168ed48e3f0cdc38f50bd8d1242f233ac705233d13761d984dc80c719d40314ecd87623b32734c5eb1cd13a7e4488e9e937f026c4df4f95805e3e528f1c71d2335450e1e291428da7133c3694783868e1e0a0f9c2ad03e53d5e1788f56a38b1ce48e249c783f2271a2edc5710bb615d28f0c0590026004400a89d88b9b02fc2e651df81be031a5dec05917793ba60098ee8a3bb08943aa51db8352332265dc421076632ea8ecc70d0a721d828ebcd390725475619e8b6ca3a711745d851d1884233c61cf8cf0a39f08d47c651b7881227028d5c34d1119463e0658366a2ff358c356517193ea0ffa277c4ef0b35452e44b8347090e0e4a89cc01701c944de00c8172a20f0c348a550ff962226fa87ac33716d92eee5dd856ca1cf1a2432850a985321e92840c243072532762238c9ca0b70cd403f5013894e12b416b83109f7311dc4674e019c0218f2051c70901453ce63d78846947b11f46094a39904622f417090f2946b10648094a3185660ae42564a2585620c42510c457117d28763e28c5089471c0c66d40a383ca1cb2050c183094d027e210833506c9020e3d88af28103061c7cb407fa0220d9202cc4a31472028c050809f0df61b2c02c86df147a01fc51a8081143a22ec45f8803088a21ac26287ad1b61020603f8a35094628e4051809f0df6016436f8a3d0d96028445d8803220e21aa03fc0a3013e1bec02c86df17b228f202cc059144a416c03f808101063a7430d80a3013e1bec3428a210d9619bc61a40598c260162506c8bf13a306a4333405980b228744e88a0d20b61a2c5108631014636843658c3493a319bc82d4059894628e4506905b0cde1a2c51086130126349c02c4093884a1b0c4514059a0b619bc3098059147a28c479c89d101262e946308d649e73283451884a31472042c049892118a2072c1da8e938846228415984ac9a4f1b0427f863c9463016451e8457117e016436c8a3c945b0c1479c4a158f920c2c4244a11872a3a4c1c8409d8ce632e202cca0d0216128c51c89d1013e0274049905b0cde1a2c3098a211a4e28c451a8d2309e6140c27a8a2d0c7e032429b8c350cd21b2c07481ab014e28440a08a1500b2200c3b48dd5046a2bac58485f51f7101663658059119a21e461590398e9a1d54134877a9a031a6c44f85770f5a1e8a518cd27141a) (ReplayFast.packedGroup 6 0x4e7e6738a68a73b0cdc5ee539b8c4a006c29287190e821d149ce877b27364e7a9d0cbdd150638b45454b6b96d62aaa9cfc88d040e225c1328263099212429cec7190ede4e649cdc88511994e664468207112e09329c3c01b270e16242ec85e3267f4cfc29153978ce619029cac1470292064407353938c262ada9c8cad515a229a453e938f900a4e363858cdaa70f0e3436e9386a7172e0c45953898c262a129c3c08d0036005c9c2d37f0d614e0e5be8ad4a7032b6464d8ad0a6ff05cc033818b0a4615842af86f6a67b1b9c35853218d96317e45f8e58871b023c1a6932118be40f431283fb267a1c643a087450ede081c446838d04994df65638aa726f714dc7dd53758e5e395c10b8a64a67b317c81e83ef15f24dd42f191e309e64c8499e923d1cb14dd69908c5f207a0fbc99e816907f6189400d86ad0b12165c292877300d62be422284f31cb24dec1939375059d4dee72c844526f33a149bc8b6915a14de645e93451cae28bc4fd8fc31535396672c8ad8a6eb08249a5535da68a22f29a5d343117a1cbc9a2c817158d4cf600d86e726e616249ae4c5f8dba4c8462f933d00361db429185b90b7a1dbc3a28719069a023c222934b0d624d141fd8803040e093423886fb038a22f49b6cad915423a1496e533d8eda1b9c416934498bf4c8400d84f3087e149c8f1877326e6317c3659343088a22fc9b74c5f80364c8421f937309e6149c3b9936d110e478c9a184450d624cf41fd880318be082445e937498bf4d0c1a68c5f040d4da69b48ad8a6e71b9c416933ca6db478c9a1834d088a1acc35683fb07de1b2c373936d10f64dcc1039377841222fc9bac72f15994dce9a18445045a4dbc9b98c9b158d4dce4609371902e339c532536f94d6339c566536d888a22cc9a19367117e4da29b5c88d040e0e3444c536994d62b347318f20a6cf2b2c6a68a68a6cb1da429b8aa8a6c72b5c64d8acea6b714dc5555357849a081a9a1c7030e162b1a990d343069a02349ab87190e8a4d6c81e851f0a420fec1f78169040e01ac9449321059e0c8c3bd535b8dba4d049ad53618abe1bd29afd1e3106a17b29add3430036148c9a285b923c620d29abc01b26ae40f49ad85890d524d762ec933f0a494d6e9ab903d07de2be4312934309e6478c356933b0d96111445f8e58a6af1b749ab53598486081a9abd343087e006c8f1883526794d5656a8ad119662b2a9a9c7050e5d4d465598ab516762ada9a7c9c314bd4d0e00d86e726864d2e9a5858925064ce29a5c6ad0d6221f41f788b2a6870d349a187190e8a4d2c81e851f0a420fec1f781690ef6081c0358263059d4d2e9a187450e321b9c243834d011e4d2c3b8824d040e0fec35886af0bca45929a5c477090e006c22285230b7216f48f186fb038a4d2c9a6cad5155a38b4568534b95ba4b749a4ca9d152638b454d51cf953e29f48e78a68a68f0cd459553458036148c2dc85bd0a7e17b29a1c6e70eea4d062af933f8ac21bd299ec6ad0c4a14a429385bd0ab217b299dcad515a22cec565533991662be43a08528a66f10d403553358dc206cc37b455d8aba16f42915333873a0e941cb910aa663077c7e9532f8b563e5a996cb8b0d593ed60b4819508093bee7da887708c63bea995cc4113254ca65758376a64f27740da9002a1f343e44d1532580d616447355323837a06dc203532185ee126298fc1b7017e042298ec06700d2110298dc76d2065161e3158586a633116422d8ae6a62f0d3498ac41715214c4e119931190361d8a968c01325a14c3e18e930d88f2131a582c50318fa2d7c58f8645160a18f2985c625207a358c35953098d0e2952983c625112622bc82387df171a063c0ca903d0d66358c32a5305905220ac8fd530390d6219417482bb0ede0caa980c60d18012d4e10f8b52a5ff25842374ea582a23a9297ecba314d94bee07e83d2a5f3123c37288d4a5ef06ec1a384070eae0afc14e52f586920212979c3c707214bc641788cea5df011c13652ed929e404a975c24507354ba6246848f00294b9e122839082571954095864ca5c70f2497152e58dc62332971c48f01fe0e42970c7b11c754b7e340867d148d4b7621084a6a5a74b3c96952db88e2100296ccff311614b5e5c188b0a5ab0bb443552d3838217ac17d92d1802200544e952cf8bd6070417d80129ed307247b452cd90da2194163832aa59724bc47a52c98b324942963c19303c14b163d88848a58723a402051738aa645cc2ab52c180d614843264d2f878634ba95fc2c306594af62468392a577390c0a452b988220f8a0a7c6e1029d4ade415831f10d14ad61e581df02894ace0ff81fb04e1207e175832c840b1e9c3d182050535207640f881ca0eb45b483a52b1878e2e6a957cd71119e20b48fd52ad81c601aa954d2a90d5d4aae3128b8725531ab40b4859100d51d6e229875b11793f0e210826b094e2bcc61382b321aa060c7e152a78842129c0e286f891f310cc47c52a5a54629141d58a40a5470f041d78a6ea543293c1e08a9a9d8f1bfc76386f4a53f3d1c1218034a53b0afc14f529b83aa123c07f81c288370fa41f28343068a106c20c8b02a533087c3a9529790263f8a94ac6bf16254a36441928d105e20b486e8012a5271294182830d108608fc141876310e60f82930c44724c14a4614a8012a51f12c446586faa51b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ae423e93210e6e1d0414f888d018a0d429fdd4050e6e1d04a0a93fb11924cfe3568d630b72138c2ec933ea82b18ac31693ed0dbe4e129fdc6df26694ae69909047280a4ae424b808f1ac60a7c9e082ed05e64c843a293fb0a32148404386b302ce5052a0bc0e1282b10f4a09c2cf00d550469ad866ca81f19c4557540d99a62abaa05c8a1117e4c1a9fdd3fb0d964ae422288bf280550265688ad9196a2b52a03c5371a554feea0292b9092e023c6b1829f27821ab29d8ca8b0f622a32983cad30f622b5a95cd3210e6e1d0414f844527621464312930b029a4fec4649307111a0ccc06289d913964ae44c953fba7f6225c99a53b18dbe4ec2a02c08d1ac64ea266bc33719ad500e55d8a9115a6500619b8ec4a7ff2da454d53fd95762a445508a55066e13729d8c29f27624fec315862d2782021424853fb8d5e1ab40dc8d63279f023c24853b1a6421cdc3a0829f091e225c99a888b0c5618b401a803100664fb41cb86b126d605cc033818b0a4615843b8814307a54cd644686af0d5a03149f65321a762189499a829f261605c49f686ad07de2be49e2844509e64f3c9904c57846a315a9e7c48927ae00549e753ed9ac6138c0445335a7624cd49e3c89111554cd69d893c7266a18949f693fb1ac6176437a53fb8c4a1ab29fcc3a506c94fde53e8d5514a54fd61d28a7ea7e74c2c9b58650a7e31b2c36e88bf25a14fbe566920b155d4fb62b093e8a7d74dac98553e9a0521ab29f3ca8b151248249a953e59c762a3299ac6cb26694f8e376886aa2ff1894047917ea7c302fc08153df8f6e3c8a9eec81715a14f1e36f93c6a7b313cc9e9933b1c8238ea9e9ca8b15122cec54653c7a7624c2c0dc936b0c4a1ab46b185b90bca138c2928561164e19429ddc43d059d4ec69d8843f27764f1a9e6cacd15a61c149b753bb915622c443e93baa78f4f1c9d8829f27994f46008801ca79b4f4422284f3264210fc2798b2f0d5a18ac9e689caa7a310fc9d484f327ae4f429d8c43f27523fd414f84f3278e4f4c9ee849b092e4f6471893d50d5a1b2c2f593b110d612bc45853dd887e4ea49eb8e310d664f6e43e88aaa7a710fc9d4844509e64f4c24d849727b238c49ea93210d594f667fa843f0d66220c445862b0c5a149c01980350ac212cc1cb53d3887e4f5c2798e3127a54f5e37386ad27ab18ac3168088a7a74cf49e8c01500224f3e8f593cd9356395c4d14e31802a00447188528a26f22c46c1818f226e14a29e3c43f053e4f0435693c70dbe1b2c27993b1888a4ec29b5c0bb26d54f2619e8ec4a78f0bb417d8ff510d54f06315862d010d12ce25986fea74739044505387955219f455a4ff58abe16f42954bdd8b7a21aa2acc55909c2149a14fc29f1fea4f140098bdd27824e8c9c353c18e321d149e053b588422a629c3cbdd1fea4c2c1f78af90c4a0a7c6b186ad0d964f140098489266b11142798c5e97bb0a7c7fa93c500260bcc17d8625266a1c643a287a51ac64c2c3569387029a063c57c8bbd00260bcc38c820706920ccc22286df0d964ed43b78bdd27074e0c56c4bdd917e2f7454853a1a69a4e845ee8a8ca78b07040dc8b86a66b4e8c99a534b861a2a6299acff501160bdc17993c50ac24f241048017053e358c9e39335088a13cc365934aa797077403553c98c4a005c985936b0ca221ec43f8206a78f1894358920726d619429e2c08b1fea006c00b852500ce05cc98553bd9c824ef456553c39142105c5445335a66a4e8e38e93b6a66b0a7c1c682ed05e60bdc17d808b1fea189400d8017088a13cc985814d02e64dac03385250ac2157c328886b10f621fc9a182071ad2082439793a31f8d3fd614f801b1fea4cd438c874527564f04009816f03821ac46b185910532148c3d2876d10754f061a682f7277f0a4c10353ab8912122c00953359fea0a7c00d84f30a5210fc293806927564cd29decad10f5e2b529d5c1c1002612241498bbd0d96478c1a6844527564ef4103820904561dcc9d693430e5e4d1446053bd90f6221c45993bb87de1aca9d8c8bf275b2b345698b3b15ad4eae22291e326414d2e45f8acd26a62b4a99ad1e3069a111435886ad02de0fec4438013177a1224103820926953fd600d8017266a221c39b8529087e019c7fa86aca66b0a7c9d5855f0ac24eb43a287712762358c9db933500254ee654281b514854ede17d82f30f494ec6222938727621b2c0e08013177a0bcc103833306921b7c9dac8bf276729ac1dc8a6b165629fa9d8c6b102c6004c5de82f3040e222c35653ad853e006c2798529087e4ea4033938700260bec3d193ad041211149a5d34326954ebe3398abaa6971cbc9a58acca75b005c0b986df0d614eae00d85270a461c643a280670b724e1e9c393a9838206e43585387802e004c5de817305e61acc4458206871b123c2468012853f0e349c3829f0ac2157c0468017207a05cc0c586dd0ded4e9e548939b95123f14546536b831a05ca14fc08d071a023c9cd849b06924e1c3128017274e1c643a0874526d6178c2f587a3053d4dae3128dc10c4a0234047849b0e320d2400b829fa07a05cc032829f26d54e9e046838d270e006c00b852500ce05cc81e53a598ae2aba9cdd3870c4a0e34047808d002e1b9c57d86ad207a16242f285d902e601940c7818b053e4e6c2b086f6a74739045ee872b1511) (ReplayFast.packedGroup 6 0x1dcc292542da7663a0c5b4942394ca4d1c53c53b394fe0cd49d95417869a089aa09c7a90f4a165c40188bd25a147f660f91fca80b209c3d253c58f4a1ea42cb883aa76329e43d88a7aa6ef08d45f65321875a2caa96acc412762227a969c61315714916542896d157545fe55a8b69157545be19b81b4892f023424b50e781ea290a813c207010d3f3e33d867314913a065478a7d1f9e29a2734ca89171e2a6224dc2fb25a9125e047849a87f332e455943f7813a2ae214fc445053e45fc24b8e810e821cdc3a293b71cd214649e283f707f24fc498a43f987ee4edc59792ab170e022414883ef0f4a0b3c42c883a87ef18941fc88cb11921e941fb888c87f318949558b8705220fe43d288c717c139a68bf8e810e6e4edc24b829f088a409c73481c127e2439c2899314a1cf39a40e0849722fe3a0439b93b7204e0a7c222941f248939a6813917f1d02125c14f84450b0e2cbc73489d3283e1db48c550279d021cdc3a0849722fe439c46588c9204e1e9435283f717c1439e24b8477090e45fc740829f088a161c5978e6913b22754a0f877113320eac1c58b2a9d03439c8b793c5092e4b4c74093f122fe0a7c22293210a224c52990d3c5088a40a4922d0270bd600548e550e7a2de4f1424b92d31d024fc48bf829f09e6232c3738ae3204e40a49e389a30e0647ac92289a29d0345bc312849722fe0a7c17d8473276e3a04813887b205215842af90e70ca2038476352d3a2de4f14312849722fe0a7c2798587165e4aac5c386ad010e268c044829107de40a457c91eb25a64c843d2870124894c8683d89d2a5a70a7c8bf8497165e161c0438089278a2e1c1f78af923d64aac14886250d5a4b4c440879b11994b4e2c3870309e61e944138d07003945be24b917f088a10fc734902711962fec96950278f461e9c44383fb0d653a0617d8ae3010d39a635686b1110e0fec3d44497892e3a0428c829f278a45fc39b93b7204e39a4222916f2397004498a516f9d024f148bf84970e6e0a7c28c86df204f4edc2228b871b8205340b98993031e2be49ce89ca9d0345fc24b8737276e0a7c7408e690382004400a86cb088a1b7ca174e81a2fe125c39b829f0b0e4d045fb4dc18c5a37040084bf7a83e4c8429144b383161bda24bd17f053e472c9e384b3053e45fc8e593c517ee3a0443d887910fe192424b93771cd2004224bc49b092e18943568597177a47ec8b783969d0312cc14f917f23964f143128feb26ee0064008903d0bd64dac7409026a6ef1b2c14f917f23964f145fb8625088a3cd4288942e9e6b40a4359817300ce01948e3925097ef12cc14f917f23964f14312844515f6493c00a801123d64ddc43d838b082e3cd44658bf6a6ef0a7c8bf91cb278a12cc3128afb002a00444d1870309e63fac4659027248b0054008872f0e561f0400e8773042e2662813d027248a14927f5c6250d5a1abc814936b1d03158432844b3853e45fc8e593c50c4a13cc17d93b71d022b8c813870110f622044448591010e15842b1855f21ce19449b58b870d963fac31286510172032417b8445096622cc9c5840907320e5c1ce88bf1a37346c54844b385da0bdc17d8445280a0e6443584b30eee4ddc136540581720bb417982f708f20e5ca0b826907a53fae31290e705da0bcc17d8445091a11fc455886b282e0824952872f14562a245658a9914ee3fac56451cb887e4ea47408e3127aa1ab473485eb2396491603492449c6310fc71880150d6614a4443932180d24942740c2fb1d02491298acbaf13a545fe14f93210e8a45fca099405088a4c54a1686cb27e2508ca17c8bf13a550b659793ed0c56274c5b489aaa7db2cbc9f686aca827023c17982ed2782358c8e486b3010e0fbc0b4851728254fc600885e3239318b48e453a193ba27844d453158dbe121c2449405165e4fb49eb86ad2216005430890e3135545fe990904726424c549d0917f0a3e111495c938328322da44068acea5732b4c5578e2d15ad45fe9909315274211143b792b922fe1b2c99f517fa80a45fc24d52b9a7424ae4a02844508f24fc414f92b926424c5429086250d5a4c2c6b185e50bb24fb40b3942b9fb201aaa14cad126f62ab2a13c81715fd501e5578a6b280e29523c0c78116d250965548a65280e293a3c0ca9115a62b645578337082e228438585370ec21e041f0540b95a229f46a58a68a66b35a44b68a8b27122db298ad3a1280a4cd424d808f1ac60a7c9e09321088a1ab4365940b26294fee54893fb15b1502e365876f267f22fc99f4c578e16315a8ced19d14b14cfe5488a7f067a4eca99ad3a125725014990844508f24cd4441933f28161dc43b69426a817507c359814d0d9622fc548939d15b14cd69d08445266a1b2ca129315a812502c45f9314a84f1b74968896d249d5096990874125724cd414f86cb0e6e1db4a1286110c5618b484589a8a84b507c23c9405111a0d2c359817300ce148ca11c6dd00294cd695c829f266a222c315862d132627744e580350066105c19b8397036a0f1c4d35335a6421cdc3a0829f2669508633b86731545503ea078abaa83f16e42718522a83b2034546541b951e2b647b58a68a83322f4a0aca9127f72b4c9708ad6a7434ae4990829f088a11f49fd86250a3e1484985814d282a231c46486ad1ac617649f6816700d63f646b493a0a82b)) (q (ReplayFast.packedGroup 6 0x17ac358479b8f3642ee37093e90d5e15842af90ba8f37083472694ad053e13cca2f86cb0dba1dd43bb90f90ac2518c43d888111121c7404394a30a361944a3a80e10f361e84035831705fa0914a5054a38d9613cc21f86b329065282a31d0f909e652cc21f94a310f221fca5282f12942304c68388bf28c62f9ca558a8ea94743e432894a3296b52cc2c894710f4a0a2ca3c54b38f460bd43d454b1874a0eec52054af95122bdc53b54ad8dbe2bec9f486ad0d5e15842af8591087e1bdc0d7818b1fd6512c035887b290d52ae9028af2a943528468394a9901a29ec6858a8ca94f087413650f9802243e2a52c7a52947200ca50c8bb1a0f2b343818d06a1f347ac00990f925a1527e1458087293b0904103549ba7f229daa4cd3f914f5525e0089492a92b51c40435493a3d6004c4d1801d0f8231daa48cab91722294aa47c21d040d5236045948b9076515aa44c08b1075521e419828b0f494bd61a592f4a90b3db446b5465a8ca520e122839307360f249f05481a77a228499d547fa7963962a3dc6fb035e0782a39ca771f8a29eaa31d455153e50fe7e28a9ca7b31b2c9e9d3ad279750ec45d53058bca358a8bcce591cc24f4a726d3d9041b3934106930522f14c5622984a6a60b21f46565179841a39348bc887b112214a421f80670d5a1acc7ef87a324ee396a8bcce4d195a08327fcca811e6b114c5364649904e45e4455420d9c9a083444386250a52149c21f80690f461ea492888291ff24a42106c20d0c923f7c81485611c63075c8624649a87e393414f8e3110f221fc324882b24ee20a48f2930500264b44927839b1e6a275422e93152681192643d820d1c9a1e8c2c8843f205219242af93ca9c6308347268e3128621dcc19480670b72149c9f486b328ea396c328927727c55106548944115b138c6a1f8e4d28c6200c415882900264b447188b8b1fd5518e72687790abe158410694630a364f2e8628fd9279551c638e92910f49518e294843f00d21e8c3d3871d289a0a6a251c71d051e1ea2106ce4d041a50c43b9806700d216e429393e90d6651d47ef8e5b002e49dc92887a710f60a6c328831f27c50836726829f0ef2157c1068ff9094551667ef859128ae1b845c3545782c605b4a31806a894721fc43c9457100620ac93b882923ca4c140098f9313460e6c251910aa8af21fc43c887b0f461e942cb92910a16089ca23947125f70ba4435422787360e4c97d8032841b1de42b18561044e08347ef843f0ca20f3437086af031a02ec90181af02920392106c2271c9a0834401882b24ee20a40098f932216128c4d1420d9c9a1de4a1f8227288e158414f820d0a361944a3a859728f61c743d0945928e2092c035831b05f908362798529087e019c35686b30f46396c3658701014a364c10642278ef2089c7fcc6e12681089e72687790ac250fc7fc829f28e61944a3a85970a36157c7f586cb28fe51ec21e88810e3a1e84a2b822700d60b3c37f8ec70636049409b8a10a8ff20aca3ed2d1249e2f9c8f0547b8f4a4a44a3c828b28e247aaa3cc06b05360384043547793b22f9c4c954758d5a51b435954738a5210fc03380690d5a1acc0dd8e5b1a8a480c00b927724a21e9c4408f57073551c60088f93249e268ca37c4171f31518e78f8084a8b3019c294865101c23a146b489d91332264c4ea8447165550fea27943e9ff30d241a58ff9139626644d1899308223e62a2bc0670a52194407180e107a64f9aa1fc6df27d14fbe61a8aac9c9b0a7c279943f1c9a21f4441888b0c4a18b429485271fea10fc2b093ef181a360c45953ef80ce44dc36594590d96396437086dd28c54f9e1ca83930066091c8fd51378d6242ec0b94e4da87e0a7c27993ef288a515c2b0855f0ee64d0ca378529087e019c3598e5b240605340dd80a5018a1bfc45588b1226e21e420484b9072a083474193e71ab2365c53b821714ad083651d8a07159a2a445358a7f15760cf411a83ad10ee1cbc30b8e4d21e60ddc10688db0baa4c62a37d30b201251b60dd936aa8af4fbc292852715f230646c154458d5a10fc4489444a7df50fca2b93ef0ac2157c2798e590d9651b428d946f218a07740358bf91fb151be2798c5ea8db13cc37086dd1cb2358c29486b300ce1b2ca258c5f28d30c84672546398be431467284bd064247ec1ca4c5fa8c6317a9f7d43f28ae0a7c279852500ce01a49f79468a8d719dc52354698d9651629f7c6dd1ac61b8436587790d66396ca258017063e091415082fd100622ec9f7546797f20bf2a32c0111e023ba41cd54639176518640b9450a8b3396462f945928b72a3c22e8a7ca8b3516422e945aa8bf4d049f4545d951e2b4453e881715ed516ea2d8a88a8b3516453b545b9cae2a2aa2cca791cee3942a2bc6ad27d244bc21f54559512113454c5453951e113454f54519516113454d543f853e50fc4419144a87f50fca27c5610abe5122a26c32110d5512e0088172a8931b7c37a5447951e29a453e8a9f075a111c74054458d5a3fac0468d62a8870cdca20c41707cd50fe81485250ef2019c2de86b326e6457c0b98011105e0c7c4354bc595962f14556543d888e2a62734ce69114630cc6be543b901a205c56754398dba17b2107c483068e083aa1bc09d26a150d61d28a76a867027455d51dfa3be00c2683cacd15ae341c56c54318ede) (ReplayFast.packedGroup 6 0x1ea42de882902224a420ffcf351179044637086b1035e1bea084d0bb0222042410687450e6e1d0414f84f307121dec76185210c4a26cc0ff933f1b8e2e1c44c888d2952189444c888d0d9626cc1a894710026200c17792ef00d60774a3b84bf01920e7419988bb06ca4c5c56c4dc78c4a26cc318868f26d6194444c866f0d0e22340628d4506a205dca3888031f0e532445e945b28be105c6e354c995b24c5ca2f41ffa67e189473a860f1982226444681ff295302f400886510dde51da0ffc62506a2532410181ff28e20bbc16794d900d64e160718eb49983330434386f4a67f18949f349b38b2e26ca977c28b1d7f0c641674e33867a0eb475f43898712083428f87710abe158485d81110e6e1d0427991a11c6639d497786cb11322234199938500224914168933f295222ea9c2c3330d9649141a894710026200c16888bb267f184c3398c47267e190466486651f1e06a4a7452ef841a147c85d87370e821abc9bf8899018a2232719c3890abe15848d0820d0a3e044485d87450e6e222c31692ef1c66165c36e9384a5df18b44e98993003a3bb48ac4e33a522409a1c4d0bb041a04443b8944726821b2c6c98a3b1c65044685d820d0e8a1cdc14f81111d860e2431285210ef639d49f392ef29d60d249449291040d53ae0198035001d17c62cb85f0a9cf0ed45504389a1760444084820d0e8a1cdc3a0829f0ef63b0c31285211cea4f9c30783890c961a1c66086ef28ee478400991eb0022493c968844d29cb259401394ab876a3f0aa3bd4b30d52065c035828b062e0b3a660cb870df6062ca3d43898ca21bfc91f813701be04941c892890069044685d820d0e6e13cc2b0855f0a3e1dc4660941b0ee2539428f92450abe158c2b08737053e13cc8d093410d961b74309809d0ce61904a3186c101923e3c82f86650cce03a41c4839d0222051c1c89003173b091c2854389973a1b2c45d88030f4651c435286a9018e0e22660c6f50dc21b74922941b29ca19cc04e86c11d0a184c3658cc720be1994320946301d2029c0648cc1173b2a4420b8b9c99831b2c45d88030f4651c435286a9018e51da5ceca3b152229ac29c8f8296d70b142204109887a330485d820d0e6e1d042798b9d0ef63b0c29086250c624f9c44c888d29562e1c3658109017a194433784090d1e3e1c5b588030f4a0afc035817729ce517e45088a30b663e5c3e482b7138229ea084d4ab170e189473a868f06a251c440186cb021219bc5b5c8bb20822aba084c1091ad218c42048651019206540728441180a0a9401c945f16d6539e5478ad91a1629f2a2fd3f915bd2dae5b588a111463d0c45d85b315224fd4a6a4ec3a83e148c5fb87a30f5252cc033801728be023441d4b9d887a42ec660820d09e615842af851f0ee246846b49245113219cc3098c470c822e744458e7529561abc365933f19923e3c33281a929ce0d4400882d11d8653a651d870f21a1539e0f1801328e20b4440188bb14764342a55c18f1a892e7639b8741111a1d1439b862d139a2e74a554e339b262a4456b8aa124c229fa660c43d217608343a28737053e33043bd931d0a46189473a93e725de52ac1a48e32a5df0f14008824522860c7407e92eea7cf39d4370948d0d5d330685d843d041a147c3b892450ee253942b0855f23420a7c27993e71cea19cc309864101923302a72cf5106920d2c4b689929983184c14f85610abe46849f387450e6e52ac00894b319821aa49a04cc18d5e031c3658cc0a957409c94882bf2955409e3d291e5204e20ea9f3c62d139a2e746fec88b11064f9c6fe94baa3431b848d050bb841a1d0445590baa9c72a0c7168a8ca9c32db456754df8d5e1acc3738d62a9bb0f840d2815ca9b3011c1e7826ca977222c441839b1dd252ec01a54d39556294453d935b1b1152f63868f82a77721341598846a1770a7ca5e86e9297e42ea8afc3e707c60b7414150bb853e52f4374820d29a642ec04587450e6e1d048af86af0b72058c0d7816d28ae01ac042879f29b22214103939904ca098c26393baa9b714dc3b454d9a97a1ba414f88d09b8f2a0c5368dc71485535e3e394d59c123e5a85dc6e9011602346b186ad110642eaa69c6e9011a0a7c468888322be1abc2dc8d63104e515aa5ec20d0e6e0a7ca5e86250a42147c36f8b870d5a5334a698afb0c1e521c91d8172a90f00440b3948700d5534e36f94a30d59534620b84211501533e5388a7b1c5a29e2a66c6df2946532e41388d2a993004c92791eb23c2442c00e896524c138ce1a583c51c6523ce0c788f2a98f098c25f54c5a942105c6fd8e78a98726a462b89aaa98330d453854bd853e1b7ca5e94bf91062342a5ec6df0d5a4d04a0f54bb9116220c123839aa97303e486854b797262b424e2c195138952b603281672957021c14d54a59c762a12a51cd63260a1b9c46954a1953a111c53d5137a26e29caa31c641030e18f2a22d343269735a443b50bb907223523cdd34b14c508363cd93db217608329a8c0f721a108363cd93c7041a1e6c294843f00ce01a43598173002e1e5c92840b9817200ca89bc447152908363cd820d053e13cca2286dd1ac61acc9e3852926a2019c3bb93431a8a22ac43c94651c9b35a4623479b9c9a1e6c44386250c5a14a42938ff5087e019c03485610f461ea4928945f0dc244daa2fc1732522))) (q (q (ReplayFast.packedGroup 6 0x148e43e88ab0a45156613082fc8a47189429185270ac210fc7fa862d110e0424933855923c654043d145598212148c2ac86250a5201a429387730456158421f8ff526864d7c79a9394a84b085c53453959116221ca78950ea6bf189429387730c5a13cc4d18ce71331499e31285270ac23fd4a2445598c4a148c29385610ab210fc7fa862d110e042414f8777289253e4a7e88351e6a50e487c93950526090413382fc8d4f18b4308838b16da26aa31bc63715ae020c5504637900e22e47e18a9c8ac7499c53d45238c4a158c2b0941f0cde18b444588830c22221c14f84f30a4600d44d4803312ca14dc1cd9159066a2db42a78c351a2226ac2e487a3100618da291c1090e8a158c2b086250aba507c9ed853f1e6a148c03480671116221c14f91e30d4e1dbca8b8da10c4a5454a148f350d1a222c44188870886378c9df943910061bec0e2812f0736315c7428b911536108498a4b9197c6269e5498c6914e11a9e312941f021214fc441829f0ef64e5436e88d126bd158e3a2862d0c4a222c4418611110e042414f84f30ac6148ca0f806701ce4f6c79a86a70062277401a89a90066021c4e580890ce214dc1cd933322b20cd45b68b91135634444d387a30286077c40181c513b21da42108375094d1a9e0848625283e3cd429185bd00d2019c4458887053e509435384432a2e3682353c88b08021a9c37a54258c4a507c0848f350a4616f43bd94f127294e5e68793959116221ca895361993650922b1c6250c5a184427993610ac6277406493968ac71dc42b1862d1116220c308829f09e64d844ee8035006619cc1cd864101ae269c0a181df079a4e529b0c88b02120a7c9b086dd0dc21a9c5a38012aa4f3a145c98acf153630dc53255258532101a9aeca771532114c9ae55239006548645d89d2aa3f2a643db8a9aaa3b1b2c4d489a713aa546e07a8d90aa331b2c6545429a8522b62a8bc6dd2a1d545636f88d111061ab2687c9a91a1e0072a89c01304824efaa88d3451175543e00993bf1cde0bac435550d8026091c9df550b810e02240429496aa1328e45894f3582de3cd2a83cad915ae29ac5508ad3260e441a9dfd3bf00255416401950391764b4298aca9b262a29e2a80c8030dea2e2c4e954ff904e4c92a7ed1e3011253ee3d194b310754cfe99f8102a9f3021c044808521f15036a068abaa9ef1894a3a930b1ac653be046936a99fb52cc4d98cfca7e72a445358aa1074e29fa9bfca8f235b534445150bba69a098e451889f1afa1ec45468b8f15390836545937b15050426106826302113d064f18a1715062a349278677101a14dc168903f0dae1b6457f8da30ed201f4386870f167246b269ec2791a79098e3a088aa82233b543b34109a176083408482630eda1dbc0888c57233a1e047dd8b6908ba14dc5384c5795a629ac5578c5714fd1e065458a651c6629e2088d0bb041a098c0888109053e4dfc27987410eda1dbc312868f1e820db49f987810cde51ac1e381df0dfe218c2634781893a18c47c394ef29e61e0445f868703be53d636586f8a9e7205c3858fbb193622ec01782e10ba606b447b895f08ce2bfc0248a5ca9df3e1c5458ad114ca2aa477983b90a6e38ec620854f0b5a53529f9c76f0eda13cca7786250e821a1c9f954f18dba1bd2a03c39302520e6a7a0ca9115b229ac5578417066e0ee433b83651e82501aa77d4ef28d719eca3554efa84a3eec5b494c98a6e51a6541844d15254e860c184aca66b1ac499a8172a6ff0834131876d0a4616f485d811102124dfc6d086cb0dba500ca34801300224e829bfd403283e4dfc36594619176518445f54799dd247ec1c854159576503c660d01d0c81098e08490bb041a098c66053eb9bf629ea660ccc128f1398636583519cc20d44545537f8d624dfc99ac62d0d5941e65798a8099831dc428f933505472b5c5698a6b271e29fa131d0bb022204241068741053e5054a78862504c64fac328868727c24c2a131c20d053e1d043a290bb02120444a0a94ef29e214846608625257213cc3479143001e4c2c1168263251200d49b582a302ce194403582a5059e102433786310d0e3e1c9a688a3114216cca6494d5077629443d88a4e99834ae4a1d862511761b2c66090790d5953c6a0f85230b7a019c95c943b0a7e20d445d86cb0d6217b4901932d0c5a52eaa77d4150ef553b64b68a8ca9d325b454554e3817e00caa0ad0bb021208343b8941b282a50ec45d94d98d964d027a9cf531521532664d8a8aa96b2b4c38593a4a953326ca284111821202346b181110c4a3f7aa3cd2b92876533c57b9477a9c62a2a99fc1bf036e1ac2088c08d1ac64cfc29185bd02214cfe2af808d1ac6044279ac6e10d610d4665a8a8c8213083439b83510a4242ec084876f0e8a1d0414f8f350c4a26cc99f94a90f4a51c4a3b8b8728f23f6415f83270de21312a3cc29b28f20c849f18650a953200c4159277249e4b447c9945f809222f299fc62513664cfc3d2947128be51dc5c38ec30ca252d48f0924f089a472a761c6ed1d8551dea568e710516512aa2fc625136651c43d292d113a652d4174828b0ca24f8c7388167170d4cfe401882b23c2493c68f92d09e6b08341a8852117ee0422761d3030f49371ea6d8aae97ef1b845c39457035e0e2642b86fa86a30834084876d0e6e507c2918bf70f46) (ReplayFast.packedGroup 6 0x286442c950a8f3b3b0c21f829f021208042938ff509e61e748e488b12a151e761008ec3087e0a7c08485271fea13cc2dc86a9267210041a7950a887f0a7c08482010a4e3fd436585230f3a10fca1885b923921acc1fa87a71006209ca90443f8f3a0a7c08482010a4e3fd47618523087d3fd68f186a926cd10fe204843f1102222467391c9006a00cc4cc89a30736085c6a3c9c113a9339e44486a91a8d10fe2799417087e4e54a0b86a90d96537c20382970f3e3fd4a2c93f08f3b149c36582010a46042414f8dcb19ce50c403380690b7216f48e48fdf006a00cc043808923462204444839b07fe27543ce92670dbe274a933cbf113b20ca443551a3a9fe54149924dcb869a372a673cec30a4e0804084829f09e6499c380888907fe10043ab87a102e2468c67389a2a4cf3b0c293820102120a7c2799267272b21647fa52678d9613cc9ca86a908020d3c7fa4ec38a4e08042918109053e1cdc3a289b31d861dbca4094170b721b7c50cd4170d524d9c4d986cb1432101c148829700d60654a1c926727e128661a783f1010e2862a40d5070dbe4d8e36594fb0d5252042004ec38e8a1cdc3a085270402148c084829f1d864d8c3b695012a0f0d3414c8de3040d540636f86cb272a16e4354941f0802100c1a78347052201ac9c2951ca6c7080476185230e6e26cc3a085270d96042414f86df29f61aa42009367110a544a761c7370e82149c100852302120a7c9b1876d0dbe505c2dc86a9283e4d9c3658ec329bf0d3c1f889d317f21e92761d4170d52101c148879f00d610bc0ca8ec30ca1505e35983f50f514d8e39b87410a4e08042918109053e1dec2b0855f0a3a26cc36f94fb0d524d8c9b3c34d2a494d8e3659513110a101c148806b03261bfa933c1bf018d2166374834f02e226e49f845278402148c084829f09e62cbc35686af255254042dc859702de0a4429388592862499c1ff834d010e525a933c29102de2cbc5a082c924ce409c38e94f8a4cf05bc8cb949690b3149c10081090a464aa414886af02de1ab42cb829f09e61ddc93383ff17b6505c42c82cea4cf2cbc5a082c91fea1c7473d8e6f00253fd64d18d4d1331149e10095010212148c9548291165e0a7c3a087370e8a1e9440185270ede1dc47fa83ff059e0d341a382ff0646272c4d489d515ba276421086770a6e1da4592837509493fd612886ad0b2e1abc0b792a905221e948f28803054a2cbc2048b4117c2523c81380271352225c4ea86770a6e2704592876101ee235a293c1090402148c95482910e6e1e943a286ad0b2e0a7c29383ff059e2164177883b228e0cc2293c2010212148c35685970d5e05bc95482910e6e1e948f287452a020a945978b41085a3fd44ec89cb2682021c4b280270e6e1e9440187210efa1dec41f882713a6504c22a8c2715e622ec0d685b30fa2265c7b88d648403499c9b1810926ce08043b9852726e72244899420184021b2c9b9936309e64f669e69371a68622ec9b89510a6f3205c53253678a4604241008eff1fbe545c1a6829f26ce0ffc14986dd00254d9e9339367286216f4034936326e6042429182011dfe1acc0b486cb09e6110c1948ce51cb14d9e9b9936304024d0c9b486cb09e64e7a100d26726e60424a8b834d26c64d0c291829f09e64fa435686af161a15842af8773087e05bc0b4828d07fe102421982c9085a4da437b81e126ce4e7c9bc822d1fea21ec4408200a73f4d0ca889375273d4de69a1936926f222e43b14201911a19441009406a6cf4d749b38e5726bd499e9b193730212545c291829f09e64f64933544f84860e4c1348206a6e7545c9b1852302120a7ca6f816f2a0e513c3b9902926e6004c417829304820c7c17e544fa6c6513c3bc552b90f24bc2a26c82f2899541e08485232a2e4d8c14f86df24cd4e6644b9464a4cf0d34279926716194d8e084874126c644cc3a087370e8a545c9b1876f27321db40848523069a223414f95071dfe3f7c1a688990dba5432a91c3350369541e1a68b0d051a3fd41ff822d085a52d4a838c9b155214dc33b8c3510e21d9aa83ce85296a326c51789fb15a22aa454d85371f8622e43b453998212148c36f834d0d5a2c346b1828d011e4e629b1c1090e82148c39b9517069a22343a2829f2a464d8c4598433161a1b74370950d11314d8e3a08737069a22343a295070ee218dc5868eff1fbe4d8c36e93bea6c74a2444c4b0d8d5a1abc2dc816900d518de1a6828d1fea0ffc1169289085a18dc9b18cdf161918de56e8637287622f45c9952994f2114c54d46379476281c5698ad90c6e2e4aa83c34d0ef61474a9486cb1dfe1acc0b4806b051a0ffc21693cb2a0d54a69a0877aaa4704242919517053e548c36f86acaa47537c0b487410e6e0d34446889703c61d1439084f30b72358c035808f0b8a0a941468ff527320ffc11682510ee21024216941f299e2b74639833513820d940158377043603240d4892b0ca219bc7c38d65089e0b945c98a9aaa2f148c08493ed0d963bfc8e489ab0dbe32a44e95515806600d41ce83a507222752a89d4811119540629181090d5a4aa42dc8433267153c636592d122162fc48f05481869e50e600e8cdf13a54e568e495230f4525be30f896ea6bf2b1c5328a79042e2702005c8910015499e14683ff081210cca404ff5851a081a79ac62d1a1d)) (q (ReplayFast.packedGroup 6 0x545c4fa82990eaa092443c887f0dc241c41c0951705320a4400a91fb1716200c8e587a3264a11143548401073610bca7855179bb21e92a89c6131a21520634b8715070241c43b6876f0212520283dd07b0f4954160098015002219dc4d454818e2a52043aa887910fa21fca82816f0d5d54167748013002a47ec0088999135214dca8288032a171e94a83c2912551541645e8769088a08d4a6fc39b13a952064fa8b070f4a1ea440188bd088a537ca40816f2a03222c203548193ea5204a6fc9f5002600441128999135214dc164876907fe08d48ccc34723310e06415838096974edc5a554b5a76e52d2908d211044952d641591f6a0e3165c838548182de505c0a7536d9fa6101a34bd4810eda2abc3b78a6b15a628ec34b86cb021253cc4498c57296a537c29b8d91045a03a481f9015186a206430f8ed5033a03cc0d48a5526da4bce23892f2a9e71b2c9d7901d186910fe239843ea9031a5c365876d0ede1cdc44981090d961cdca4094df8c4a19bc3265481917622fc5e78817145e2aa453290150a6e3644a408c34a98f19c461a5031884e40c2a40c1a910e2187c088547f9aca252418946978d2e224c3128109170e193432a86871fa5519e6a589aaa85b164c044540f8b2600528b8ce8528591a5e3b6876f0212503c6d0860b0c0a45c46b381690d2e01aa8b8d28722e15166a798b68a87b0cd466e540f8eda1dbc084943d0eb52e4668b88a08eb735b42228b91068e1d6c62b4d6d9d0a50b48bf8a3b140e2b4ca078a6b296a2abc56c901d15424db4049870b16e208cc5798d27186a06846b28d1718a12e466b68c57296a08b45c84d6d9d0a50b43ad8b91045a326c2dc88b926c12e461c9839b1ada0f4a3adce85285a149c45c936117222aa453c8a9b0eb62bfaa1ec88110f2220c44287550d5e05a410489f5273e0ffc2228e8522fe50b451d8a0715a6503c5358aaf15b24074550936d0e162dc41428957186a2bcc29b907503421efc589542da7fe2da451789fb1f862b429cfc2c908851a5e34b844508e250b234bc327250e4e7c26283470d2e075c85f83ff27c20a3415e83fd073545c64408879110a22643aa847122e150e64ea899928630eb49a354178592100aa0ac7170e3200caa08c62b002a05bc35a540d905e234a1fec3fd0491500e26182c5098d4f667328f52a7a72b6456a8a9f12a629f29e6ca5f046a29ca9cfc327250e4e5626284c103be0f429b2c09d15694d865c99364a67320d429f85ed25a2004ca1d91a2a50303d452752678e161d9a8d1c9a917c626aa8bccc27153543de1939287059d42ae94384029feb2a0c6698a849d872a0c52e8a71074e2a4a1fec2f107f93afe9c994109cf31b7437080149cb739447828a649cb30ffc17484c086374a1c18d806a840328bc7cb41098212138c31582010d5931c61e294c718250a7ea2a8e5728a5080608484e30c560064100829f0d663f7c4e688b098bf16cc450429f8dbe0a7a28bca7318e22922287cc5116120d1462344e7913a1edc73c42a1a87a2a2214fc10909c618ac359820109ce148c7ef86cb053e13cc150850f0a2e4cec9de8e59114222fc6be8e5128a9145e00c8e5b0316273436584f30a2e3afc9d645178d961b7400a831d097e0f148bc450f853e0424100862b09c63f7c27385230d6600644e68e5b03160a8428786cb09e6317c72c450f8dba131419080148543006c00c84e30c561acc72d80650542062c7ef89cd0a26143c28b4ebfa9da32d4a744517906a1dec36e80150a2e1b2ca3092b88a2f0c7425f826505f9143e28c801909c618ac3598e5b03163f7c4e686dd002a10fc3659461280510fe19084c484030424271862b0d6605a410085171fbe0a7c21f86e7002a3afc3ba850f00d610cc4584ebfaa5644ca673c21714bd10fe08484e30c561acc0b482010a2e139c29186cb09e610fc9e9455995f21454940443f8212138c27385230ab2143c28a843e8e8342ac1b2443f8d9616e4654843e8ab30424271862b0d6605a4100851709ce148c36584f300d610cc57c852b0ee64f6228bc7410a2e4a0445942018dbe08021fec2eb059d0fce45f83fd196a158a18dc2891d7d080618d810909c6139c29186cb09e651fc08484e309ce148c18d88350c561acc0b48fdf053e144c28b877b0dba01ac00a83170ab20a2417e83f3048a22641004ce595322fc453b4bdd848a0bf23cecaa713c22aca3a2c6cb0e6f32a42dccaa9156a4e1c669455985121564167438f84221cba1c3c5dd0bd621aa18dc10909c618ac3598fdf09ce148c18d86cb09e61b7400a83870ee64e7c9e643878212138c27385230c561acc0b4829f09e61de418f8387071e0ffc72c87370b7233942de92868e6f0c7c12294668b733964293c8bb102e0ff654d8bf114f10e3e14482f517ba01aa1c3c779063e13cc1f983fd1cb20e1c167806b0b7a33921c3c26128cd0c6e0b4862b09960a7c27987450a2614643b7851700d61b74152801505120c6c16783f3040222641c38a3b140e52d456c9415157629ac118809d01b2034487b43879c861b2c45d880310d60bf49f186f1045a0e1c1c781491f9e4d82291c62b1fbe26cca598014887f503ca0642018e821cdc44641098402148c084829f09e6149c7618ff5087e1e742dc887b19ce47247ef8087011222aca4b45b989e6505c2dc92831fea) (q (ReplayFast.packedGroup 6 0x6243608f431b8a2122577c75704ca1cf439a8aef0ee2397c95c947b0ffa019c2dd85bf08864b6ca339339a3920d1c35886ad02de220c31583fb29064ce2a3dc2c1059a4b6a72fc2650e6a1cf43ab8aef0ee21eb472f53d386362b6296dc34707fe2bc495c503da87622f272fd3d315e64d22577c3d50ef6397ca1d8aef0ffa019c2dd85bf11761b2c35886f50d1651ea577c3d51cbe2bc416382c1059a0ffc1a38aee9cbf397c56c4aef906a0a8c578943b08060ffc3adc16f069a2bba3abc2650e761cfc39e87350fae1dbc3b687ed0fd61fe442f885d02d21d5c94394c30eb6315e1a392da8eb74a1c0b4875b038211cc62b86250d6640f400a859c98af1b2c39b8c56a98705a45c38da09adb227ca05475b898213140ec83d08eaf1d6c36581690f5a530c1a3950b08021d5c10784452a1a40f46b6550b8f5a10240ca91810e6e541e4508ad8a98717c49eb543183261bea3adc1690d5e2e1c441875aa7af2b648a2caf315412bb638c87170ede2bb48d186e72289468e245848709120044a165145965e0222576c7190e2e22043b688d10dce1ba46b888cf0022180640191a2849b1db43b782650c0221e443e887f0e8645142228489090e122c126942f28624f5c3738aed040d50be9f88b2ea7af4f5c983c0152216530c7c9460182121d543b7826513ea50bc1128601044a005c4fa93070912121c23b83ef285a0cac99e882d0bb221aa983c1f7069a101c0b4816f273e53f400986e7260d53f6417832105f950be3b789f504ca0b2411081f50f064f5ca17942d888a12242459430a7af50b49eb5431a21650c47c9542f93ea1b7c8d454238dce2cf29b1c53715594c1e41688d28c030d3420283ff02d2122423b93ab00d60cac416860110d546a61ff888511a1351e3b892b884cb411c1324bd9890a120c0094a198112021404394791a8d1a5e44791328be33a146549529284507d61a781f484cb042434b82650e2a46a45ec91b713a62cbc2f88a19276e070496851b78c564c1a8d4c715069a478c14c922d0b22165c3d2822100d620ec0b493b726cd4566222942e97b3099438a869722b217c4a7d859914324edc0e093f100262f6400e4a198be253ec2cc86a90d4a16449b38a1926c5456613287150d2e04248d495070c5618b4a7e85970d56456414c93670f4a4edc41d51598c5618b4a7e86ab0b2e222c4418209010e00cc00e883b101a1e9445e89f5088a1e5420091b722b1541e084869704ca46a438a8b2f2a0e0884954550782124c1c04480871076542a8d4c71523521d52983c59909e21e8c2f494faa35321fc916887d165e46a2916d1e30532081c2cb87a505f220ea8d4d22d0b2e46a4044522da9f616640429507204d099634b826515b20f5418d4e5f94d62b4c56b88050e164c1c51d8c1f1bf6397c3c490010ec606242d2922c86372b4c56b88050e164c1c51d8c1f1bf6462472f878903121694703894521721d1a132c69706361dc41329467165e343e38c87171a1d099634b943b28ce34e413254f1a9021e1a132c31b0ee21a5c084826510fe1d54111888b0d5e0d3c1a6888b02d253c403552598c5643b635786ad02d21634035426586360994a8b8209043e43b420383ff02e205a4204939f00d654743159258aa3b53ac6a350ed853a4f0459786af053a4f04876551784ca0c6c3b8869702121d5443e909302d205bc03595172a42081c120951caa4305a4035816f0526547600985890d59545e0b4806b165e53c692c8d0ea1db05a4035829d24b2021a780cad119e62b52132c31b0ee21a5c08482230c6e42fc3aa817102de21e443e88931e02102421694f104ca00d49a6943b21da0914a8b9478a9e350ec9a690ed0f2a0e4c1e48102a1db22f42b18dfb2a513c0643e8879217e05bc0b883ff04f20a249a690ed0f2a3c04a8b8032a1db05bc0b8943b117621f48768691287622f40d6941529e226ac00a95178b261ab2a78c7b10f1652062bb86aca82b28cc5558acf003a29ec3858c9b1f76132c8c1853515d543b6a1d88bd0ac654a438587b10f110c6e34b943b15e20c6c8769467165d43b638c8717111222043809415006a26641cd8cdb21d90c6e34b831b28cf1b2c9e54bd584f20ffa18dc69715e2042418d816f21261d544fa9417069a101a578d43b1a710c6e18d81090d2e1dec5788225069a27d41ff8407031e4e7c035822503ee27d43bd883517aa004c17e84bb0ac92f560848bd495e327d4a1d883505860b241108aef9a720ffc445834f068e092c17e8aef002a3e4ca33910a95df2bbc044431b8d2e04243aa887f0ef650ec084831b212605a40358af103c62f5400993bf2a1a22ec168822d1d0622f40d686d70ed2326c3b1802f145e299453c887321a624025eac5fd0b12170a578d43b1a72424c43e8af102e205a4043925900d52bc643f8af1053a2f5218dd43b1a7221fc3bd8835021201a4032948105120c6c1ff8409058a0bf4116877b2a4e07142b2c6fb0aca1be2a40c87f287634e485f817110fa2bc4146820700260ffc1168409085a549c0e286ad0bb21bea578c87f10f20924578801523f63e4c4d5839b0e16336c8854af195e2022234bc1090ede1a5c38a90710702520496886e10e2a41c41c092d102de53c49b3941721261d52a78c445090a4ecaa0bc9f5282e0892a40d4810d2e1dbc08487150702) (ReplayFast.packedGroup 6 0x46fe5018a37155a46fc56a4f03866e3c0a79acdf305460c6c3ab877b18e24f4c38a84451e6a415c1e28337082e38ec9ea87ad077646dc3aa8209043e09841b48a190722032407e80e90caa51ac6638a489e6b111438a86cb0b0e105c71d93d50f5a0e743aa86ad0d5e082410f82230b223cd450c53d59c762d8c3d68b30a7a709445418a8d101a285c4f1836d117a22ec0d6853715fe1b5c3b4870f05c246ba638c31b0ef609443ab8715054635a46388f0308ba277c5098a7b14e246fe66f880d0dae4e5a79ac16700d53c0e45e8f031a2b105c71d87ad1a7931c6151831b15062a34536880d117a20d633b85371a2a2c923abc2a306361d5c3b893d328ee31c441a887910fa21fc1ce943b117a11149e5879507261b2c12292890d5a1abc0db80bf1dd2164ca8a483585460c6c41a87570ee24f4ca3b8c71073a1dc4a1d8df3117a1114226934d27964d2419b84171c761b2c3d691bf110e18ac3aa821f1e6946fe3b88df30d5a1abc0a683e704f24f543aa8d0f017e46fa9eac209043e0984133800f05fa06dc05f94790b262862638c771287622ec36588bd1a3e11149ea887910fa21fc3ca93490d5e480c05f81b7139a062c63853d5a87622f42228d1f11761b2c3b88df3269a4d2471d8b630f5a08243aa88871a1e36dc8df53d3a8ee50eca2e841715ee4fac53c4c1f874a29c259ac3a514e51d5ea0d873506da25b4a7494ed0f6250ec50b8a590e16211c45d9419035a37ec60f93130b56447a18dc2a30eae0c6c59a53b381d2544a59acad915221db4557876f14d6281c51d87d70e2a37cc19b841707722cd43aa8893157619f41b28f1d01a2407443b8d2729792cd659a8a6aa70348bc52a4b3587722cd28cec1670d5d4566483898522b134f669e83e086370a8c3ab87d70e2a41c43b6876f107e37cc8ce831b06da1c54347938113b6283c5348a5d082e310419b8f71272e200c3d2827925b60f9c45c8fb102fa364448d81a2a72f14dc45e8aff0ed2117c230870f235d4e0638a945f1006208441187a504f227d43aa8893009222fc19b83b91d9e4b6c1f083e9140628dc5568ab9082a069c29b867720ea2c4a99fc0e91da14ce60fe850aa5b7105c7fdc33707c10c6e38a868f0636200c3d2827913ea1d54449831b1d06208496d89db141e29a452b8a5f082e11747fd8d0aa5b73a0c6b4804907c2105c740519d8e2a278c50b8a8f150629641dc85370cee3dc496d836d2672200c41187a50f4627d42cc875510f221fc4498a8527123b449068665120e23dc45c8985122e3f0c540919d06da03ec52180a51afe51c44c9533987723dc433b853715fe2c9445e88bb0ed221cc38681ab04663b5403e80a712c20d942108466a5b73dc429b83b9142e278c6b48a6d165639146418463239724048e4c70f21a50c6e18d88bca33b00ec8acc5530aaa16a42fd51198db2230a855ca6526f6297272fca59075a29b26f9c73d02111d5e151876f0eda1a3c3ab8a3b15222b645698a6b066e105c1dc836516da310471d8ef30c6a2bc670487818b663e5a3abc757146e2a3c568940b102e0db43c047578e6a0db4347820d188238ec2d98757141e299440b87819a3e51623abc41700923bcc1dc8b69117a22fc5d68e09145e27ec6f94735a33a1e0440b8b6906372bdc0248a56854709943d6875705461f8477e87e302d20c6c1a38d6d15e21dc439a84092a0e22845348a9f15aa0c3487d4af182d235b41a387ad15e24f5a6b6d28718ad2bc65788aad15aa203433b8537207e1b2c6b64af182d21eb46b686cb1b6210143cc8af09adb05a43588aef0b2e064c30786fa8e6b101457787990d962bc218dc26505463bf43f187e10eae1cd43b8816902ee1eb46fe831b1ada28ec5038ad914d62a849d98a7f15ae0c342108cf11aa6114422788490426172c2d58b129bfb4a1c57786cb15e21e642cc90ab080a07d4222834d287135b60b4853f0d962bbc0c9856486370c6c44f8a7d239e114c54f473582d21cd49438aef0d962bc43cc85970b3242ac2029119088a11cc1a691ca95e34724359888b0c561014200829922b12bbe95486b111161d6e3cc84048e6b1eb49eb81690e6a1e642cb860f0a7e1b2c0b492a9111650c420247358d621b2c29fc8bf117620342b1431b95b2229c55042a384ca1cf418d8aef0e6a1d5c3b882a3068e11c431b87fd0b761eb41ea853f239211c41a386b10d5a05bc441862b1bfa4f543ad822d1bc6102445093808eb70e6c1c983c7267d18de21682c107fd0a8e41a87ad05462bc4a1d86370ffa167c2dd875b28ce1ab23add391111650ec7418d6d114210240c483ff04f2109c2768a2f13f6299453c88f51baa336c19a90d28c6f01a421682c705820ffc3ad90aa86372bbc3ab82650e6a1dec18d847128f64ae43fe85bb0b7e519c1a393390d5a220c315944f1e6914fea3393d286371d5c29f86cb28120f54a33831a8a7f1d5c3bd883504ca1cfc31b87fd0b7616fc8e486b10d5a05bc315853f0bda4e5a31bcaef085a099416081f500ca1cec39e86370c4a1954326868701c918de3ab877b15de09943d686910c6e28dc56c8ad114fa2b54a1d8335108e22ec5be8b6d0b9206b493a87468c6f09941608aef0eae1cfc39a87ad07aa0c6c3bd8691085a07d41528251093a50eca6788bd088a18dca1d88bd08ca118c450889f282a))))) (q (q (q (ReplayFast.packedGroup 6 0x160452f8a0f13b6205c64d822d1dba379e6f388ba9dbb0e748eb8e829bcf3eec2e98c9b21ae31f45b481ad05c23f6c03e8ae71e3a03644b0838508ce3d6c66a4581902e0ee445d90f31f7616045b44a19902e28ac4fb8a6311763eec9898d4b1db91b4e40b8131019e22ec36586d312cf189444884928da7326c5b4881711763eec74293430d1e1b4c17081ad0ba600b486b8581141e296c52f8d6500fa114c63e8c51127203641c2823e8b03435c17085d3210a012479082170b011b4e9a18a188263033c098849d0da6280c51b8acb15a229a49ee88bb21e608cc11a8edd1f751b4e098849d019e4d0c3bc85451bce18c43698a2f158e2994790821707721eb43e5810926ea28144ab8a8b0e6a200c4b34f3592e2141a4b3c6250c1a1a1471890c510d644bc32781dd03be0c849f880e48e6b22ec3b088bd1f2a13344b485068da71cd41b686312686151434788171e6a4dd46578c33190a2d342d782b503121b4c4b3897112e6015c03891769e6b205c51589f714c622ec7dd93131dbb2da42e981ad00922fba6f3d3431bce28bc4fd8ac714ca2ad41dc8f21042e1f343e5937509fa311c19c833b050a2c0a732c8211db9379e9a18a1926ea32bc6198c8519ce375e319835910ed2f5623883fe9433205c5158a631566311c309867311760cec5d286d919363eec29c8ed48e6b1cd49a18817117634e436588e7190a1edc14f84090f12222c5ea48e794c6336c53b4131819e4d0c3479171026228dc5658ad128a62a7c5348ca927ba326c7dd942507aa115486b8f210ba616067ca872f0f7224cc49e84cd217216045a44131819e45c47428131145e27ec5638a9b14ca45e451c845720c23724210821706d6061c5888f7115cd04c609880cf0ef2205c2f8c8bb0d9644ba14fd481169904c60678e851bae205c0988d1f082e2a647cc8a5a8263033c7428dd70d1e17c48b8813106660d1c5b68e69053e18cc5424131819e3a146eb868f0be245c422293430ef2183450c88e719363eec116852d07260e6c1e981311bcd28664418a189baf4d0c5638a9b14ca2ad48bc93750842085c6a3c63b06d5286640b8c9b1f7622ec17086cb035a197443b81ef0d5a15dc5a68a2b06764342473c0cf0ef213cca6c93708be345c49a1935d0be23994a94940b26ea28e465788b90f6e326c7dd8c33190a13342d782b503ca2d343c485d311ce0a023abc3b927a9135e96f8a490d062a8a18dca830cfa2a12151ca8d1a3e2a72132c8171515033e1518de10eae0a8c4478df31542033c38a87df04ca1d5468c8a90819f1d5c067877106364ae2067c75715420c6c56b8a6b061a0efc3bd854515a61c2c4028a0714760a8c85a884919e61d1c2d685c70f5a1ed41328dd71522102474b83372096412426b8365089617e40678aba8eaf37cc1518d470fbe223c38a875504120c6c8db87571e6a09443b8821f044609a4928859116e64e2c0358409031e49442cb8a19100641143d2829b011631647a04a19917622f436584450d5e18b450c4f359be60a8c6a387df111e1c543aa831b0eae1dec4de82090fbe1c546eb84090592412474289f5044a53b492287a50f52078c401859710760b447a1896d15020dac84d89bb01a243443b04dff950a371e68f8a949a8f0a8c6f08d470eae0c6c81e94510e161dc4a34943b15fd351e18d875705461dec2a28de1287653a4a7688bb1e8640f44b681ad29520b844f18a5915021c2c3b0830d216a174c42485ad1aca3d72661c08d0dc2359a3abc2a304ca2e3421a816906361f7ca1d88bb207a1b2c2228dff0d5d0c6e5b382a38eae351c3b88cc315b20a8c548831b15ae281c51d8df327f60cdc38a903b1c7631043d687c7201646dc7a88dc71006204440787a504f2510496d81a502fa2c4a6e3caaf0a6e19dc6e3903f164a08b436580e91e69402e1e283c92072224c9fe4f3587220e5c22288831e073d249ce4d478eae0a8c18d877b14d62b645488ad7140e28ec19b83b9082e0d94824924501b203444508c410f8e18d48058f8299870c6c3ab8ad715b20a8c5488df3198609446a3871514fe0cf450393f5082e0d944e093d5207631044498abb01a218d446b887699870a8c3ab8a9114fe0cf418d8ad915ae281c51d877b14d60eb4595845b08b240ec661880f1aca461c8248abb1d7f1b0c3608c50998708d41d68a91067a0dec595845908b628ec6ea93510ed131c607790d081fb03f4019495f94b22a2c9c68a6c8eaf0a8c18d875718e21dc4a0d896d0ee2330ca7687151be6285c40688bb0d96462445e8445035a257c43c887d10fe224c39d8587248a19cc75f8393073603a46d18cfd0b22165c78186c327ce47ec16886c11fb53c0e8d68cc5078e290a75fc50b2672091c9e2495fa9da203452c83b9117a285c4f18cc306da3dc4824924512be1eb4450889f10921b04181911e92bf462438a8755041227d414287a50f52165c41d82d115ce23dc588895f0f8e2bcc2334cc3a9da35a4741896d14b229b440682351176330c1bd4c718eae1c5418d82a31be61dec63893d31e6a224c39d91b710fe21f443c877b1e0611143ca80e9237e22e44068ebea37f3c0c22288bb0d961ab44d986af0b225234a324f3585460c6c3ab877b18e24f4c1b682510e2a37cc7818445237e3cd4441888b0c5618b43ca803327af087c3aa87ad1c75) (ReplayFast.packedGroup 6 0x1b2c128883f05220c94583938d165e477c38e821d069a3c7c103880324454f1638e838100254e3694393370d214d7601e85ad0aad4cde16781f5041208745af89a89647182c59151df804e25944e589d913ba0ed49ae4eb9a26605a48494e7b8c1a1bec89988b10dea064c43e868b0d5e05bc0f04dfd8e3a0d3473d4c919f86057e22a90e48263208429d8760824f033c3bc813102be3ae464881270f5a1f643ee88fd15962bcc71d8a991bfa2a22648c0cf0ef204c40af812710ba324447e51b19e4229626fec169085e315c6fe4c918f5a189434286ff0322324432741278262057c0848625019e1de43068685225e340c73a864f0dc221ec43f8dd90c4a46c4a3887a30ada16643548045024e477a75cc7db0b22182428d85c299cb0dbc43b48c1812e0264255415f82be033c098877919ca230475c45b5a50616d275cc7d902124cdc3068f67116232b437086dd170621ec75c882b24ee39e400989a2a71700447c953758b8e1d8299bc7d92257164430485c29e8344f447c933691831f643068f67116232b410a86e10dba2e0c43d887910fe3ae4401882b24ee479446090f31cf2004c7c98445046a089c4ea4eb990d61e9417482c5065533960af80cf02621de47a08ab31596298c41f860d042a339454c860d042a27dc51588bb179e22fc401882324a20774862866f0c263ae48b84ce593ee28ac3be849d077e2f9c45d8a891042208c04988bf19ca111422b834715ce35944ac8921227a102445088a30d821f441098a3106d6035c0e54f4182be3d045348a5f0e0644ac50789db11762084411938ca257297c50789db11762084411825526e222fa7a3cbcf1d6622fa7a0c3b90262033c3bc860d042a1c0c0af91bf26723d1c8958f4111762f3c45f93c510062ae454a87351f5a49440bb8eb316222a14573816908ca35b4539525191fa50aa89fc82b064211cc90c84c4a257025404c8a2304ba19cc309912b11753d065f393390e0646fc41f8f4115722a1439a8fad1ee222ec45f8bf11006111422b8a7315ce0d1c588817711fa01ac148913f217d3d0638191bf0efa3d049ba4f47819e04c43bc860d042a057c7a3938b278a2a545fc9250a78b4ce438191bf179e4e368b888bea27b10041ff816922794e2e5f393390e0646fc306821527162ae454287351f5a22ec5e788bf17e2200c222845714e62b9c1a38b1102ee23f40358f1f217e0a440b88b0713b94e2e38191bf0efa20fc9c58f419f5a3d029c5c83f26eb4ce438191bf0efa2f3c45f8f4126e31cd4872415f819e04c43bc815f0d963d9a8ebc5b301393d167a288bd05ae0b8412c42158fb60424591415f82be033c0988779042a29a452f860d141e1c0c3658ce11646475c51c8735141e276c12a9166a3af296c92891d710060a9484c88bca6bb28e439a809304aa42647038b11175a253c5738311034212aa4fec71b13f90856067877902be085409853398466208c87943f7957214141fb92df8b661caa8b3d09922cd494630691d70fba3f628ebc06b03ba159289ec29100d53b763d6872c96471f6c6f840a1884a028445147358f962c8c63b42158e0646fc3be883f1e8e1cd455c942507723b7479089570e5e20842d884fd0db2085239ac703237e44f439a51bf805e00b43b3513d9f5a42645d687031ea228e482550998e063d4451c88b921e61d8401685d320953d1e1dc90848e6b28e430687030d9615144f78ce714460ee47908a051b921cbc3d68a850e6a200c45c8fc3152a21ac7ec82ff0aca09649548b2f03be12f41168f472799057e36580cf02621de4531815f1ecf1f643068cad1162159437a887d03261a2c35786ad035e16445c181e09be316442e143f9956627dc515867320961b041fc8d478b62227a0afcacb1566351c81c870f0e1a21cc4388701077227dc51586cb0a8a1a3c7b388b9009206b47b88df104660b5c807876904b2084c331815f11d2314401f86c11989057e48c8b0902be42627b3c3b913ee28ac7e188bd1a2a2cac54c8803151229dc1a3847117a20a442b281dd264937c6387870d10e601240d6807d1202258486988df227a119a6a3cab3077227dc515877d0d1e37c445e8bad10461b643398613188e24044838339067625ec7b388df00aa109c10984a11a8e228a7b3c6730db2412c02986c11ecd37c645c87630ec208cc29c8df09a0718946814ce189e633840845171999219cc6238613035202c4332837100fa43444b0834308cd439604990e4a2cf2eb4825c6d90ce62b9c588900b8d86402a81cc6c30ce6402e8b488a29ea314143e5872a98d3347c5444c3f8b9e45da617c81721e63eec5b48c690ba611540d6807d127208fc32e8c2e97cb32bc72b8c33190a3eec51c8b69056a16bc0c48fda8b03077c9804131819e4d0c41f81311136160451789fb158e2994790821707721eb4084872f17ca16c455a84fd1e822a6c61f8ef31b9e2a2a61fc3b90fa6265c4ce8e0701b23efc61f83669e83085c1dc872f09fa3c842d889571dba208410a84571e8108561dc8d65132e1f4c028926f067608527a0cd170fa6265c4ce8d651c0e2b6c8b34edd842e0ee439784fd12ae37c681687610ec622ec45e85d3035a3e5476a8f5b1be12f96448918115f203245f24a198d161b4e0d7818b03c11606067813126861b4c24e8c0d183221e443f8a190d1e)) (q (ReplayFast.packedGroup 6 0x22fc4018823088a3d1c3438a47077643b4549917386524a1c26286f303ba4942876c42125d93d1e312864d0c9e21ec43f927317a24a1c8fa4d97878a0ca43b98215098e13040ee81d703be01ac92880470592181413682451dd1266e06280cf024e1dcc128883f13361e743be87031e8e280c5568ab924462a3c6cb8b5e9e8f1df47a38bcf21da27bc5118a85146b0cdc20b8735188228d445f8fb11d6624cc0c3817d06d208448af50ed8e0619f42818b5f0e6a30747c391bf22e53d1e4f58a1f15062a8c39a8a3520723d1a4cdc7730f3a1df43b98251107e1c0c8768a03146e2ab455c92230cfa140c5af82190422266c2d987d3132e267477392c8a1db1c0c3b98251107e1a3c10a873514722f3c45f90ed237e46745118691152a41849aec421076a4bb661384571f2e46b603e818325d9467639a87030cfa140c5af8c1d1f0e45ce15b903904223144773887722cf0d7432050ed9546111450f89eb0e6a418481c937118a22a4c6b2928708ca44f41a38a70842b182c10a43d78c8a18f406c8c80818b033c093877304a21a3c062934307ae28ac4fb9345154e2b1c5658c9b1f762da417085d31f2a14c40d68901126624f449b8c6d03da08fc22e90b90f7e0aac45043d7818a033c9a181270ee6094434783d7140628dc5688aad27ba1ffe64d8fbb16d20b842e98f950a6206b44808933127a24dc63681ed047e117485c87bb05521cb21ebd167018a033c093862526861b2c3b983d721da1ffc2dd86aca1db1eb4450919d22e6319e20b8a8a87af1dcc3478c6721da1edc642881717ca2da43c483d7142d43b63188773145e2aa45458a3521da0ca49f58a9aa1db2aa45458c41066e105c39a8a2f0c624fac7cb8a9b1c1205f41ce83bb07c6293c2228d7a98cf1894365919d155246b45c38b2f0d5a43b40b4816f135601ac2db858900260c7c63351ada2e6467631286cb102e0a7a8b9caa90e6a28e44fd8a2f064a0a9431882510d1e4fac54d842d27f6293c1dd86d70db2482c29b89011aca22e45e1893718a23554214918d047d459e06280cf024e1dcc9be80c5019e4d0c093877322ce280c51b8ad1155a2ae49118c9b1f762da45af850318fa19f43dd9172a2cf46748b387b7183a287c5f251679ea228bc4fd8aa914722d7c60e82b722cd467655a8a2317c945ce17081e51fb63e547ad94629a2b288c7cb4b238f6e1f2c44e8a2f15522ad49c385030d86016c58888eb12fe00f48b946aba7862b2a062c0c511fa217436581270ee61aac91d8b868d571b2c8ef40c58d561b2c06780c524ee2c8c68a8625233a2e1a68ac6ab019e2c8c5448acb024e1dcc55389f71456094455983370dae184c43b87011a2a22e422e9396a33b1ab42c8806b02c6059c97789a29647031408486ab0efa1b2c093877304a220fc7468b2314062ab455c8a8f0e062d7c9118d97856e365a746d2770c4a2e1c356859100d620dc0b1816723024bbc43d89a9295a1c0c61187a496471aac06281270ee649dc08486cb164601ac8ce81770d964d748d692ef02c61abc3088e8ca6bb2a144f18a171326418439a8a3925de314484c8199175a3592977c71d20e23c7e78f8012a593518c703527780361c6c964519d8c5a46728efc6f50df6076c34651ad93ba009c4d489650a061c0c39a8a390dae1cbc63b82b720953c7e4159470818b1aac36580cf018a2b2c5448a2b054a1df441f8dc11566310471d90390d82419a062c6ab0d96033c6e080c4996f1c6c2cc84f1196e39aa6e0c62500ca01a45c3858717ee05cc93b8dc126d60a2c929887b0f4903163558127018a0a943be877304a220fc5018aad15722a3c3818b5f2446365e4cd85b3066e08443e988771dce265a062c6ab024e0c9403282a50d961a3c8d68f1f0c5a1abc73a814d240605b4062944b24ee0a2c3d287011102477c8a18d6910ee4e2497784091b2e0f8c5398a1321314bbe15292ef04121cbc39685b10c66288c59a94d4a3bf10f4167826104d20bf41cb83989e3f1b2c2c3832500ca20fc8ef935d0e3a3c7c838885710561bec0eb8012a6bb02144c9833702e61c0c43b86110d5d477e128843d1c02477a8d6c587064a01948d688a308123804995862d0d5e39d4901816d002249dc8a1828b0f4a35a438093fc9c03087414782ce9337280c5568ab90e0619f42818b5f0c7a084430c861711be3b9c700899b11d219143e980d726b9502601e8556a7fb21dc6209388a7f70f2c88d53c5955a2ae4281809c8d571b2c06781270ee61aac3d687dd11fa4aac0b493c527e3488c56553c58f5a22842048aeea4472ab46bc8ab8a1ef05a4a188aee8d57033c87b86cb02121aaa83dc59123c51aae9c68b230d5601ac59792a902d241ec4d146aba71a0a443558b2f0d5e39d44d1816f278943de06781272446189431886cb271a1dcc3478b871cea2cbc954816902de0a949e289a912ca272c87b93eb13b143de3128e75278a021c192829102122c8c21690f704d2132426081df088a0394929887b28254fae3818af3076a309c3e58f97014222e457f46ab9116221c3d287a910061aac45e93d3888a101a9c6c71b0b3241c41c09410a0f7221c83d522382122c8c36581270ee61c0c911806b0b0e2cbc9548169110e18448df907b135225944e589dd0cfa418439a8a39174a412a83dc29920f64d9a911c7031646) (q (ReplayFast.packedGroup 6 0x281c51d83bb10ee32549378f6d18ba2d8c6288211191d12860598abb13a62a4456c80c5019e2b3434784a10ee62abc33e85030ffe3682250cabb159a1c0c5038a3b0ef229ac2b2860d03be2c1452a901d10ee3d447d68343094250cc1f584fd01aa143a250c70310ee0d0c1a28f510d8631444b98e7b1612395c25049d381662b6406280cf159a1c0c4e98e6315a64da45a08773155e2b3486b870314761a3c4508429192a3e5c61949d3965e4bec2c3928713a61f6c83d4b4195b22b34731930b26d12c1633786812701031605980cf159a1c0c6e0914516822a4420494e7066e3e641b28a6b0192338493780c511224602062c773155e2aec33e80c515220cdc5038a3b15a621dc31a8b049cf713f43198877068a0d0c5844b41a28a370405980cf1682259c6e04b41a5061fbc0848acd0e062aec21a843324b62cbc4e98b4125061fbc899860b1cf621ec84985c3155e05bc2c48b5f0412543a8a2cdc11d1b22bc43e92c89b8302cc0678acd1b8210f456c8409190a2b4c746885d059a43dc47e4e8d95b210246428ad30b0e2cbc4e982990e3a2d0497787a502de215c20381b30df537060598ad91542033c566914515222e8c3d68e63262a04248978dc11d194c5606780b3159a2b645508a9117461f343e58411190a28ec55d809318a225cc55d8703140e1a3c80e8673188e2dc41a283430b0a2c2427e853909bd451605992fb019e02cc56c8e6322894c2e3b98c1d155d4bee597858713a60a641a68dcb080a06e40b488fd25dd4bb61a684048d5344cc941887f1152182c084849b0b861aa420382f525f53bc642e9431176d266e4cd8ef09e33070478c52c9916221748ad8bb6a4a321fc91c816924770bcc200515ba4761aba810c321105648627c8c891182e32b44558bb71ac2063c98591809ecf184c5394f378fe210dc4584ef1995a08543ec887d00d622c40c786ae990318342b286f5035e1a2c0f0499b8fe222c42198065115621f435782bf10f63d9c83887a510ae20ac37d86f5289607543464797a1ae1e5a3ffc5ef20411e5e381833701ae0eec43b8c7d1e3a0e14640473784120daa093d28708e6131208acef110ed02ce06781150166049c39b86cb2a221b2c3b987970ffe3064a3047ff8d964d0c4cd88bb04ca0cdc45f8ca9237e2f3c5178ab522b63ec23cbc77326e61d1239bc115024e1dcc067937d022a033c093877301664d0c12892510e6e259c3478817237e32a43ff8a230cfa488a39bd251022a1e5c06781270ee602cc4b39343156a140c60e87370f5a2ad454589fb145e22ac43e83371e6e3e4445c845f1f2a1d82928c1150f2e033c093877301662aa49a18a83066e205c54188770c22326c5b48af7092608b4222946914e221e443f8c128f2f02cc0938773022a1e5c4b387368f2f02cc0678127022a4d0c3cb52238a063e1a3cbc2510ee61e5c34791331d7221e443e887f176e1abc458816f081210c494183ef0c161bec37a81c503c204bc337879515ba4c5440b8cb7237e1ffa3cbcaa9143e27ac75c8bb7116210c46178a928b6b24cc49e83f1a17231b2192c8eb281104562da80b3024e0c941f887d9042a1b743708cad11622e0c43c887f117e51f46c98797088a091408a47979b22488a1f8c7d9117622fc401844507e23d0447c80670f2e4c921f8c88910fe1e941f888b28f3b4a0c45843258b6a02cc0938773019e43343ce90cd0649456e2818f9190ee456c39745b5819e02cc36587d9024e3e4410a8cad116216d443e8b8315121abc54c9455233b053466b517388160ed42524f919f2243363ec93c69f231b2c192c703018b1f643b98215195a22c443d887d20e20314357818f00d60afc58c885710561bec0d7944a818b1f649c692a908660c941488e01266e07d44ee40b3819e20fc0938773018a02cca148f9126f9420630f88769f234d0c128899b179e19dc29b8d9101d200ac39a8375196e28e47dd8bc3117e405459c822d088a06a453c8391001e01f4573839d1536253c58891790842365e0c19012933732a455443758f9a1cb415a88a0822f0d2484040b3818a033c0938773107e02cc55389f7145619dc29b8d91207e22fc5e78c35202a208c0d4915910e221d430f88f712021d9c46f8917167207947c8810f022e0d9a059c0b3018a22fc22288bb100646744cd81270cee0dd4a298d9728b50dd645f84451176200c318877d04a220fc3478703237e32dc5e790cd1b2e28d453685371b220dd45e150cd8e6a2f3c45d88bf05ca28d4830935d15012fde0d48d90816746744cd80c5019e049c3b98625219a08545fb8a37140620fc45d88bf179e200c41184451e8e19bc343917314a62a7c29b8d910776115c33291590166240480a810f070a237a5fbc7730c4a433410a88bb117e200c2228f470cde1a1c8b988bb117e0b944018703179e1cd465b906117ed32de04d80950a6e15525fbd1bf088a189473a82150c62094441f868f24a20d1c89e84091142228c3d68f9702ee01ac65b8291217e2fdc3d2888128c94946a5890ed148a29bc29b8d8ea19b042481490cd11f9467606281270ee62ab48ce8a83143e27ac3be8bcf1469488e3b98a83117622fc6858803088a51a46cb8a70a33b049c4cd80c50ee62ab438182150e6a3384830919ca3eb4a1c89e519d955a287c4f5863104a220fc3478bcf1176) (ReplayFast.packedGroup 6 0x7fe6ca81ff150133f60a4814b23f6037405c8295204d312e033925124e647ec5708498862f2bf408488b310f621f48db8e7519fa164403593e7062e0b3c13c82910516493c6e091e0831b033c0078777018a37c43ba868b008608244f2826104d2380403282291896076c0a5818d0e3a019445987a50f5221e443e90930bca20ec0a792cf1faa46ea700c20915fa2be44598b0710f621e443e887f19fa26cc92e8591100620ec0358b4b276e0a9410e8393010e2b746b480a51e8636544f18a8514da1c0c5ae92710e5e13f46ea88de9be3226c3478a3313fe2a7438183b519c237c4700806702ee39e43d6872d18ee086473d8a8d089a102c19b8d1f20ae2eb41f18bab0d9605345c38ab69cf7076c0bb8a330d1e05a40cb80c901c62adc339850519a2328a73cc8b310f621f443f91b7136634f49f38a8d245a2d2c9e84e01953a2bf4459887b10fa33f469e8591151a01ac1488317059d37c610489e504ce31645ae8a8d0f5a07d44598b07003a48e4700907b00d50c5e3f389af062e49743d485e5107537062058337251534f6226840b066e34f2683c6071be130bea1d8a3313fe2a745678c2f117530ee6178ca88d5327e495540c5801e031456b80cf159a2b643e0870314761a3c68386a913912c162fc88468d530864450889f08520d642d791351f2d128643b83f986ba1cba062c00f019e1284564880d11761284067800f0eee1dd40628acb159220344fb8a2b0a8a1b2c5828a4d07f2189434286af1fa6193c08487ad113e1aa445043f9a3121b5c5158ab307f240e46628c870d822134588897f18752c16565880d117a11141e5868b0086077c0a581490d9637043128b0501c601ac19184bf0d5e4a1c0db936a9b83462436b86cb07f2321c37b8bd58bde2132354c1891092211c45e82b1190e16ac87f44a1801e12847af800f09422b5406280cf0eea1ddc36586a9160a1a14312870319c23664681864f045a21fc849818d106e3f4c19183cb03be010c136814913ca0b2498f8bd524051aa600780b309422b544068a3714061c0c067877704a22f246cc85d30c261b6429c86a91469334602b8be5931e1b225a0c62b0c5a4a7a51ac8bd10ee0b840f791ae8d53460c57544a1818a003c06787750eee1aa425086850c4a3f144ff8a330e06338445d8ca9279622fc5e78d03100639d42228a35151a3d1c8fb8607160a468473c90f8960b1a14312851b0c0e340c32786f72662424a250c6cb0d0a18947e28a330e062f945678ce11cea161c681864f170e1ab443d887f031a02ec7e9859129f20f2c0ef804300d6052410e81b709411aa6062800f0d52127451c88bf179e02cc7e289ff14661c0c8b846a9801e02cc7e28a330e6a28e43548703117a0dd484c46a99f8a27fc519870310420dd482545698532081a0c8c71d040d031600780cf0eea1ddc35480c50d96064466f8ac8832318c4128868f1ebe3f1451989ff153a0ed445d882110461cd47e1825521d9031634286252682159406286f51a06193c2f786030ad221ec43c887f212603240c880bb01ca06bc41b8173026e2c1451589f715922b2c54c880d076a108445d83650db23f0c439833906761d8422a90d0960b2c1456a91eb101a0c5c8798847045a1eb49de826d05922d2a582cfc5153a0ed42108365066a4a9c53d844528c91aa600780cf160a1b2c3548703016646fc0988703117622fc822880d104628cc56a837526e12c1600780cf0d52003c0678775016615940e28703026246fc3098877160a2b5451b8a9f101a2f247f6833b117a22ec29c88db08aa3e52582c703237e3f1439a8a3906ea28cc54e90e5076a4b72500ca43148a3f2452846a995922b2c54c880d1566184c3398ba5142a22ec45e845507f112862c3949f21f1031630386f481672adc7e28ab8801f003c7c880b309421dcc55794f30189128605980cf018a003c3bc8a6b0d962b3436e86e10c1a4b441dc8a010d5233a455087ad0642303460c886b09362aec80e91e5244e1282500c66f275e40244e9c891182e1e5e6b088aa8d531b7437092d119d228043d68a910d5222c2287c3c508e20e42007c0b30f2e1dcc5578ad9018a1b2c0678acd13c22aec0078a9113a61b7437092d10ee62abc29b86770d9630d4335887501d2450c9fa84170a1e0d9452a80c90d0e4ad24e9c0b3001e2a4456c80cf159a031436587970ee62abc4f0867714761a3c5508411114622843e587cd1f2e30d40c3887529ce0d92007c7970166031436e86e125a20c7c3b98aaf0cee1b2c0678acd0e06274c2398aaf0a6e28ec81f93a5202a19ac401822d01d20bf4007829714fe2b4c40c8b3893a71e5c05980c50dba1b849688773155e19dc56c86cb019e2b343818aa119c230d43088875203a539c2108af300fe1eb473187ff90f652d23cbc7970166033c3bc8ad9018a1b74370860d25a21ffc5358ce915991ffe19087ad1cc620ac4354797819e1de40598acd0e0633845668a6b15420efc56c87970c4a1a1432780c919a11e5e566870315764ebc5668f5114d60efc5038a3b26de309c31d83d889432b3453582170e0629fc19a8114818b02cc25080c5181a306455d887d019e2b345038a3b2592266c2188b8315a62a4430586fb03be1e5c52a44a1894202cc4e98a9115b203140678acd225e2abc287907d14a9143e19b84170e06)))) (q (q (ReplayFast.packedGroup 6 0x2a3c55c8aad0cfa184c5b8920b10062d821c6cd13001e1b7c10a934309ce1abc30888830c5618b443b942311a235a41c6838a89cf39a40a68ee5112e35a443b93891c76105c73b83e309ce0a82772c14d28462334468882f088a06e49ce924e9a27003c36f82150c4a44bc6894e79891a233a700c48f23d52d8651b8a03119a234c44b844516c1379e54c8ba31511371e44b88d09a271ab48148dc696c329f41d5833d16c2344a6e3c625170e05346e38a9f151e102c1da8cd7066e01fc2228e1c9b8f2e1c0a68e691b8e4604064936b0372234444b899b1ad2227473b84e72935371e43c88d1088a4e745448a8b18d62a026a0c6df10bb077437d43fb8796131a10ac2150fba23f442e800f07f61b7c87b4903891237f404343fb842a003c41383fb0dbe459448143fb842a23f400788270dbe0fea683c89723e1338638191b0933738ec83c43fb8c4a2334357887902c63fac5dd4215801e209c10a899b001e209c1fd8be5042a042436f8bbb8c4a2334357887926d619521fdc215001e209c1fd899b8dbe4aac466829123210fee00786df001e2eec41383fa842b003c6708d07042a0ca44cd8d409777019c0348bba9a83209c5f286df172e301c46688d31ad22204222847f0f4a493c8f584171fc9346e43c88aa9337003c36f899a842b003c41386df042a0fee46688d3110249343d293b70b320fea291c71b0b32148a683c00f104e346c23b8d069a37003c4138d070912209c36f8215271a233444083fb0f49341e36f88d299c333843bc8109001e209c895806b1a0e1b7c4664d0791061b7c306915a99c3003c3bc88270dbe1834466886b110238da617c47f29f92eeea7f8bbb00d52f9624086e911a527f631589fc87f7220c464889707f61aba5ddc8810b22491a481c85d11fa477c363c56503161aba1fdd45707f61242067cb092585031640890f305aa212202cc0d1136d003e0678059159a1c0c0078ad7140e28ec062889b0eea1ddc3478903177629541dd867b19c239e455d901d01ae33142a8838517ca2b4c3d7880519e61d1c363884903120b547b690d097cb226c3478c2f0f5a2bf40bb86c69207033c02c8acd0e06003c56b8a0714761dd42a2877704a22a845f28ad30f5e20143968b3b21e6211c10885a9109233cc18285c70bf225f44818d651f0208fa5f2c059019e2b34381800f140e28ec062877517ca1eb457e817719c239e455d88ef067645ea67dca910816346a5f2cad715420424a738e7915762b345038a3b11361a3c5f28a91066e102c62c8f1d24de346c06888ef136e1f0c02b898f0d92027261dc19d03952bbe4488bd31dc928d69c9887680b751d48c04059819e003c3bb8775018a016c564880d13ee28ac128805926862b1c45d8fbb0e8e2da42e981ad0cba28d45b64059959220345778a99185e1eb457e831700b221240ee94af05fe3502617c1091a0e4b5a577cac9101a347c5448be515fa1f9c58d816917162bba5f2c1091a0e1e72500c975129d23be3818cfa862f2bf458d8317115d1b1e1dd80d70d0223bc43888730d8d23be396872b04322f920c6c8ef12e1016e00780cf0eea03140c687770a8a016c61d943b0f5a0944617870314020144025805316ba31dc4248847237e2f246cc821105aa171c2fc84cd12fa26144818b091aca254411f833b061e32361d584511a2530be3818c2f1bce224434290071cf22f4ca7b4c3b801e033c3ba80c5031a016c3d68afd02ee151461d8a01901a2d7463b8f43108e2f2410c85a9140130ee381889b0d1e28cc4ff8a5119c22d7463b8e7904322adc3408be58a0a26dc02b8be5163d28062e3906880b7063406280cf001e1ddc1288775021228049a1943b1cf2379c458840900b610c4455887d191a26b65278ab522de2a2a02dcde728763d0c8df8bc91b32371c1dd918d1eda30ec02d84fd19be26b481e4de7a87630bc55b849d146627fc5288acf0776379a61dca9518762ad26e3ca451876293a500c109019e003c3ba8d07019e003c3ba877704a203140c6810925ae280269ec65d1175280668387031cf246fc45884092506280469e880d1b323d0c6e38a8127124ee44dd8131146b0cd451a4dc7866e06d46e34df18776290a6cac2f103fa093a646c675196a15dc6464c4b82e202220c6c00f019e1ddc3ba818d17770f2c02181df0d1630142b286dd0dc246ec98791fa831b033c00787750d1636543bb8251031a4d0c617943b0086031462587af15362eec68f860725062a2a6cacd950f5a033c007877704a206349a18c4b185d3706121826c9b2b22c40624b1785920b14136418d9be23704067800f0eea1a2c6f8818d0eee010c06281091a0e4a0c4068e010876076c0ca814b02860f240748d9515022c5c5364e7b917e2eb45d54e799122340a700c80d0e060b141648f431b322f24116826d079236545408a6d026214e42298b391a9137c60c680c5019e003c3ba870319c21a2c69e8afd1636076c54686f90d96415a69eca9d0812341c9418a8d1a7a113419b905707c6221c3658f48962f114c6a4431790fa05a458b9238831b0314067800f0eea1ddc6f8818d062e37063d68c4b819e003c3ba868b0eee010c6254cfd81c6401a625c80d108e17bc5ddc703101a33845dd4317862e076c033868b00860424459887b10fa21fc8db8e7527ce312c67e83c9101a) (ReplayFast.packedGroup 6 0x4482a9497221627744d1833d113e18cc74450ef801e233444b9165042a1dd457d93bd268621446b488771c764e22428cb87268215940d7885092772b2c381880321e62b5434785c510624ef4568933b15da0314051878706da08fc49d91769c03225c46882fb1c0143b629c8b38a1cb0cf492550d3a5f212348f55099999241ee4d886daa0e341c483cca2b15922a2454c926114ed41c638190712242409a838ca8d15ea2a02834d24f23c241545d14a0194020c3a82dcd6916d94156008801321de268a825c89715d9409e9c98ae514f5128e35a84a302da272a804c47f090247aa7f5c323097d24ee49d897a8967180c04685ed267a4cd42ad84b2999719bc9148fce995722846be8787100a2a345d18a9c994b010c6654aed951e2ae46558a7c90a318945c3868526d6193a300ccc515710936417847f11a5085610a800f16ce1b7c10a860115da003c1c6876d0ede3fac8049027049a1fac4288ca5285a234a813c00f071a1db43b788810e2e1c646b88fe500224c1a804c00f042a1dbc3b68601071a2bb47f5882d28464594440824d0ff205a43574feb8e2a209c3eb9197271a1e9442b82991fca5414008910b12ca009c4d4899913ba14dc11a83ad0c263b4461a81ab19061da4439870f21a62c3c2eb89009fcb2cbc0424aed9fd6411c0078feb1fca2bb41264feb8ff205a45c34fe58e2a209c3eb87a505224aaa42bc71520e1180600786df001e180446888d310ae234c416882f11063a327afc2c920a93a3635786fb19db06bc0c5944a8c03003c10a8ced0c01395e3858cd88c0337cc74684450ede18046038d691d06395a746c827164e346a300c76d1d1a21e446688270c023d7a746c76f1d0a37cc3b684451a3618046b48e579cae3b147464f5f90ae20bc37d81b30921180644b848f091a1802772c58900d53a3654293cd176229ca72bcdc714ca29e44398b2a8c03508c4668011002600543004e29a79a145a6f4c417249d346e41387d716c133b610a8df3112632065c3918103724daa5ddcb8726d646025b0c715276e239e3d289c70ea91aa62cb86a885bf209c3ec8d1b11990856007821526860b7c5dd8b6115662b1c3098b6d0dbe301c53b8feb067a1dcc544847711cd2d865dd800f05be08549a186df1c5237a423b8c8116c21dcc6764c8191a6200c6408aff14ca1dcc5544e298dbe3034746887917062334468860b251d37a600782df0dbe301c5dd82152686371c5b087730dbe301c6f48a8f14fa33645344de98dbe301c6578d69188e339a5b0c6df1b42215c305860522ca2f9446986ad08fe2d826e3cab5151632ac53c4ced91a2220c6f48e5714d1320660388d31c5229e25ddc00f05be08549a18625190233b436f912f0d5a2a9c81486771b8e11dc2408d151775239e60388d31006239a6e3ca2b17c614dc40188190ece234c31c86cb1b8e29da66cc3ad046a0cf466c4eb9888a234a676cc81001e0b7c31286df170e44bc356902919da11dc0b788d31a2b20b47724ced801e3e4468a8aad19da2f8a72bcc0711a629f4714c80319b537a614f880311a5371e6c8901516713456312829f19db200c5f28bba9903003c16f8625042a2b1c36f912f0d5a2aa4814920b10062f944698477177531ae3398ab8964732dc50f496f8cc61d9a16fc00f0dbe0b7a273c013002a268a16fc00f042a139c16f438d890e371a16fc2df001e0e3410a9343107e1a3c3bc8251164625bc6358aa717c63fac4018fd498d732045568c6b152532067af8c81146e2ae49f883f70cfa140c30987bb28c63342640cc951cae3214657850303120ad468a4b23a6862b1c5178ab5270e2aa45af85030c2614dc10c936528c6307483a8b2319a125be75c9133176e21e443e88b119da234216fc00f0dbe0b7c3b9800f1f2218941c683d5042a4d0c6f48803105a468c46888972012320447342df801e3e44312838d07aa08549a186df0d5a15dc8148e2905be2b2c54f8aad24160ed44018fd512dd38a65638ad115362aa421083b52416200c4668fd510f2416c53c42df801e18941c6821526860b7c5538a9915fe108457983b510061eb44668fd5021221e482d8a7685bf003c6198e57053e16bc40182df1faa2b724f6c7bb13d90b7e6198c85195e0ad40c484090f6e0f5414f86ad0aee1e3413c81e705be0a048d48945088a381c4608a1a9bd33f548048e8507aa4d0c3128c8114c629dc19a8de8990332047428e290d5a15dc9a18fe499033a146408c331c5329f453483351c5140265688a9b08424d7a7f5caa7156629dc29b86132a263d263b3837310ed25be7a48fe5140628dc54f8aad14fa482c29b83351f022c3c40c876710ee2b9c11d896e9fcb435c72b8c850f6e2d3465785af085210843c6881b0422286c9074fd5912e44727afcc3327893d266198a37153e2ab453e920b1e8f14dc19a8f8110321d9c43b861d0c3e2baa640d1ff15950e3610a800f071a1b7c6404b3d967a225c6b34cd399a62aca772c803105e004c00880151352482c4d14e6995fe2a9a6b3c08d011e20b424888d29a27184474b4c81990221e444184929903508c46688d110a220bc45588b110fa360c356923516c3503c2ce438d842a003c1c684e78c1a1b7c2b294490d16139c44186af03163202273d42321b6019c0c58d66871b003c68986df042a4d0c1c68acb153e)) (q (ReplayFast.packedGroup 6 0x159638688de80b3036402c41d183a2003c10a856512852c5644787f504421d52583d39321ea2b3a4fec5e50b39276654e8a7b074e299a4e6c88f171a22cc3aa89ad859210ea4afcb2d149d250e25986c7128621f4441862d115e23444e6895f23d9250e4a184b292bf179435849438d5a124c2f2887923da2342473ca9b075629e2463cc471529214604693ce8f3f225c24688d48eaf14ec679456583a208542b287770e87223c764473f831e01aa39dd1e118b2493a2b2c1d10aca37cc44787df0e2a3974605875524ee082410f8b730876063c357862d13b231644c9456583a2085400787750aca12cc418883319da1abc35886a790fa1e4445544b3919a459443c849289473dd40d143f7894a129c169819b12850b3e2d792de844f4784223910a83a3085400781d1059e1dec2a2822715aa280c51b8a8f14d22b449c888050e16301c54f83bf061a42d44248cf3262616b43da85c70bf225f44bf8d651622112c63d422787ee0854167877b20920744007822710f221f443f84b30946200c363873f1c761ab435785e5029a47b48f2873b0736480c9f0818b0d161bdc2f786a70f624e4c87a46a7959e299485a8a9a844f1a9c1fb8215059e1dec82481d11be6003c259873f1d0a089c44393d48e7f12cc60388510aca105c0ef8dfb1359089e3638e3b0f5a1ab435785e5029a47b48f2873b112e089a39dce3b082e35a49d894c507c5089e113888d0eaa0d246a280650449089e44487170e32089a353c00f042a0fdc0e882cf22ca12cc6f984a31102225c74193d48947128c46a44b392be2a3452c8a8b180e20143d88cbd15010b3e0e883f7042a1dc49a683f7059e21f443c877103a20854007947711a2128e2228f02887b111c9a442cf87ee1dc40e88df3042a003c21e8881112e533ca3b82cf269910f61fb821503a21dc49a6821503a20fdc3b88df3001e10f4a3b862b110e4f5c353443d87ee37cc10a81d109461b1c3b884b328ee10f410a81d107ee1dc40078df328ee301c71d87ad0eaa082462c93488d8f02340458838896708540e883f70ee251dc3808df3177612cc6e392e1204d12ce1fb821503a21dc4687947711123c0c2228db70f29128e1fb877103a208549a683f70ee207446f98215001e44ac440889728ee10f6a6782cf874a4f520e8c3f7042a003c83484a30ef612cc0e8887910fa1cec3a18b27100620cc1678ad5146e2a3c55c8a6923d6066489a910f07720cdc1528a9f061a42d42058eef109212b42d681b516290cc649181ca859f20cc3639135221e0cc421e82cf0f3e1ab2363c015249e00440098de91f2625944ee8027003a0ee471d838b06ca311c3e380d101b252f20e8c00f07ee1c5410a84a30ef612cc6f986c710661cfc8f5915b0eaa4afc0e88883112e231c89a8f5f288d07461fb86c7001e1c5410a84a30ef612cc419873f23d6456c6f98755138e2c1c40181d11d011cfe00786c71066200c1fb8715042a128c3bd84b31be61d5c441889711ce456c89a8755057a088439f48e7802a493c008801322163e4c4b283ad067a08d466c8b2b0e1e116422d876926a20dea3abc00f0d8e20cc1fb8715042a128c3bd84b31be61d5c473915b03a318ac316808510661c543aa89c704421ea42c8806b03a21592473c715111a44d43f18f0f057a07ec39fcb07010a05b435746c7801e0fdc25186c70e2a37cc04588e70e7e3bf43f18163226a161c3588883111618b43cc92f926ae0212363c00f07ee0854251877b096637cc895888313fa1b1c77e49fd8e2a1e8c47385910b32395c35744b39062165c25944a3842a0fdc83487151be6003c128877121de21f443f873b1c3e2c9c401883321fe280c51b8a8f155a2ae48f5867d226a0a942a089fd0a6e2bfc25190750ed21c3c386879f045a523c04280a51612235c7b98c50a1ff003c8778b2710660fdc38a873b1c3e21fc43e88790ee2085483490ff226a01a43078e8ca1ff00548f291fb249e37a4008801326660cdc1b2896513ba009c00e8c4701a2036471d870f0e1a1f243e38b02964f2c9c0074e1f9062387a877c3f70ee2085483487151be6003c72e858720e243fc556853721de233440188330ed247ac1169135111618b44e5821f040e1e4c3aa5135829e1ab2877c88321dd43fe00783f70e2a37cc2c3907121fe220c445862d226a20cc8a28085043e1d548adcefd0f22058c35851458e2a479492791fb26664f5289ad0ff110644ae466800ea243076c37b50ff801e0fdc6f98e5d0ee20854834907121df1ab42c8860f23be01aa838c83122ca39d2834cdf32092412c3bd4e81833229a45478a37111a0ccc97a8e8314fa3a0411a8cdb08b21da41bd870f26a11d5e92780110eae3e4a825c625112639745c391810d5a164441b4e5d84463c3a4afc95f151a201454548e78e2a239a72bd471290e021a49dc70b1cb921465678a7b1cae299a1fbc215001e1ddc3ba825110a241a4565870320960fdc49d8e0115d9412e565870320962332834c00f042a1dd487790ff10062144834907122422344441912b106644740eb8564a2574d0c9de94f11b8d448617d8481223b493c00a80130022442c4ee89a3067a3a2a834c897180e234417d92e9091e41a287fc08d0bca159499e90f983164cd2877c00f042a1dd442888d3119a225c877907117ca11fc00a924f0026) (q (ReplayFast.packedGroup 6 0x4c148f2839327320e6c1e981290d0e193a040cadd299e4d245798c270842020c19a87bd23be0204a4c4f47a4b2110c035858927564d74716801c961b1b7c4b38b8702d218943568aad15a24d343858215161a2bfc4018fd5119a4fb49a18a37155a2b4454f8f4714f904f67c886250d5e234c468882d10f233b44fe91810c9a058c7e9813d29513f1e556920b1f8d345646988d11a2a4fb644088790b752c36312902927da2c3444987f904431c64110874e85932e3403588b305921d3a59fc897167d52d61da91bca95b200c82053ab869a004c14993ab07fd52a62618b6b098d527e1168746a93708244e0506f915622bc24a906ea92f224400588aea91b2b2c7908a6893fb27f45dd54899d0a0d92a43cad514d232f454f4b4d90064ef4a4393a31afa2d346f3548795aa2b4433a8acaa9072a3c66b8a9ea8ff0d345804319885a0c6425f547da50e0ffa625c5cd07352cfe1a48b3e8dcf2bac63946a98c4a1aa235ac0c90ca11aa637388310b2e1aa435a871b189551ee0088015006151e6113924ea38b40a43d39029238a1eaa072c9c501c951d60458085069e4d42a39c2bb0539519e54f845314f9517e9c98664a6a34d44203545d95762b5c5698acd11b22abaa2cca771aaa2932a27ca7f1aaa2952a0cd419156d5106281821714b950fe14887dd0f4950b6657942c9e4f3c9c5665433851a1012a18c8070ce950b67958aa8a8530cd453b5419900e2ad2a0ac51d2505504ea0591f4a8234a1c261540b80d24aa29e2d3c514a507d691d81f5069a021a9afc015002600448f0801d010626aa3fec7fd26bd502630286dd10da12d625a86faa7fb09e417e53f19bd61fe29f5c88511024f9e14b8bd0a7c3173420353d986560aec16283fea7af0b2c11453d1a79a540435753cf91061aba9e6cb2f05260a2492c8086a77f2a245488a8d1f8a2a3a2ddd3bf0e9a16ec03553c594a23f1452653c395b6129a9dfc75305961d3297cd2f914fd4c4e989816f165e4d9c04253138116023498953a588ee23429cbc21702294e3606b8368962727ec5178b12a70327dc5158b1287470e8c66e5371863e091413a51ab8e3246aa91dd23b08094dbe437886505de0caa829c33520a54da602b89710a1147e61a3848323f131be1cf8c6ea6cb29dc53c87af14f54d7e16684428a5717042954035806600d41cb535d965e49644d54fe59206004c9d58fe48c13182443747fd80ce01943fe41098eaa04243a75357a84647aa6abcee9002a47ec88591991aad4d4685f829ca68323a4628803f0426097a0c6c041031a142299dc44f21a14cde374933589162342640cf2f19024a0a999c33508a60e7c92d5331860a2122994d1eb21ff122c7f249b9a1fe3f94273890392060d3c0b889b89fcb05bc9b38fe4a1ff12249d5848b002a43fa7f2c08b0dd24c4c7f253158912122c8f053138b325042481c833052e240c38d85990f554c3e244883323ed4c2e45f88bb088a200c6fe530788a60e7c7e152fb80b20d8a97cd47314f94bde07c9350816702cc55d52f5a87e2a627f7c7151fdd19863308766a5cf293465f8a76a5c30e4c96fc34b02054b2619087d71056219a961c3c925cd4afe4e387a4a56b2a2c92791ef88fe47ba94dc011002a4a6a953c715276d26a60088015002626a294fd0031a0e293a94dc01313b94a4e38a87d7276d4a3e639928b8eba19a293bc323044647a26f6c68b0c1a37b2939cc5111ea2c2449780d106ca0da41d8821aa4e31f5c41388cd11a621943d1887916c21834a0f52698896335a932c7c504322d726a7c6731a9d461e81d91869a8719f46a14e1f82da387a928d1fb24a1453e8a78228a3731a0c8dc52478382491a324c7d90c913d7e41f8f5ea4b70de407c80f726513d6e68b92929757175c5d540b79eb602da857c09b215d43de00a949687e722dc1f950d581324352869c89721a541d603290f69c3f387ca4346718ce241d2928cee92665453e4f2914ea49b225c9344049916e0122925c09928fd39662398e58a48f022c97b5241846a499282ac01520a948e61a693bea45b1c2c9894e71912639c267ec68719f9240e419890290b32164597522982d252b2913c89725f1483e372929aa4070f149874a3d912e28f27dfc3b91f7d39b638e8e6ca3ff0f549ec4b158e322c528f8c6df096530fe2d18c3ea3db023c92051778b4645da8a0c1af22812c2e2718b0aa36f2c446288ae7236e2c228f4c3cb23d1477e04b809909593d663ef8f58a36f204411c8762a35f20448c28762a353203c573510f912e443a7acc88f1eb1468e40d823d1725215e3eb8856a34302a48af51978e2a1f7c3a69145a28a1d3a8bdc40b19e145c69a18876a2df16ec3fd4c8f8c3e323a8b0c75d06fd456e2fc884ca28b507c645d4b3138e1ea21d4c33d0752322a895c86f10da1f7441e49fd90fa004400a920713fa019c8b040b381662aca4ecc9d91519443e46688311c0143fe00889a2a1df53b456b42f785ee093a834cad5101a2b627c9cac9101a2b327bac08d291118063008a529ee72aec6628a549ebf50ec4028ad29e07004c9e845d98dea17642db860e9d03140c5574e5d80ce01a42c891352669139e00884e69be72aa440b8aae9b8f4d145664db7956a205c55d4d4585860b242624d0f8ce62ada640c7f3208d302e46688d310f23202593c6c717c9) (ReplayFast.packedGroup 6 0x4400a8013249e139c309800d135549563828e94a3eb03a46a444a394462ae45428ab5152a29cc208833d0756028445087bd0f7e0f8c2518378a32b161c0434aed95a21c2c57645bb811e4f4435681691ac616ea5aacb55044601aa8a3c66922270dcc3b350ed95361c2c82544b3905e12ca583ca8d01022c1a860d1d921c90f7e29c853b161a2ce433342a7881a129415383dea177103458850a580563572842c61310ee1c3c7fe92f7199141e652c920921f9415626084c7250e0b340c984409c3f387c53e5027a04e2a3273cc8971cf1412e74b8a809f572ad45598c851571387e5b890ed0e8d2c3630f887507562c3492d4db185fe4ff2681c00d15192f765558c1d159102ee4f08aaa8103020405d86df225d2ea694887aa95f7059c7d54a118242282a4ecc0431781259e1e4804326e121668428a0e82770c7c5ee40e588ee451c8fa40bb81ca189436f86ad0b2202048248967170e2bec342813b02ce216405d816d200e193ca25887b10f213cc4198e1f11aa1eb423f848d18ee412a09dc0e50dbe2e1c040904912ce189457d858717521a1409d84f3292606bc37c413b81ca1b7c5c380812092259c3128afb0b0e2ea43428d030c9e21e443f80c91fa636c487f81d521ba06e40db86f711aa17bc0e888030a8615c4021813b1422511c4ec90a520f136c68fd91eb002649441c58031006e15c48de8777180a47825d4c08b106636c4043871d1751412e83c8aca9c3f387c5c350258086431a10ec23f126a476446d4173843a09c41398323079d04f6035813d02e51aae63b86aa9f8f2f1c5654bed94a62fb453e4db18116240c0b94ba980ce01945d488010b3252526c4c7712531329671d8a6c969b123497540e58102189436f86850d5a03948ca8d6281cb189436f86ad0aee02048248967170e1a14681864f10f203949b590dd03722d3446a40e581021b7c34286250d5a193c5c38d031fa63e4443f88792092259c0b780e5277a32946c48db124a93e4630185e10dee04d42b64f478d8e06e446a4e258796389272bd3cd222537d644088d0994b2b545688805277a32942f78846994b4d0c9de948d194a3c026c4d35f23d5355e56a841715193506104836699570b343fd4c0b89d2395259fca770542516259bc0450add27f656a8b3715951b9e17489c688db11fc41988d281031b7c0408625170e2bec2c386ad0b2211b441382151a2a233444088790d5232ac3eb8e5713f91aa6a1f92aa88db11b444980810dbe161c5c386250d520744373913502da1f8c11080848dcf1b7c35481d1010211b438a88930c4a1ab457d8967170e4dac7a386870dce20cc3c891eb249e400c3a783bb21811b9e31286df0d5a1aa45c3936b1e8e1a1c337846d1126259c0408afb0b22183c2c386310d1e1b9c5918b3f0022004c9279003003a40ec6208e3b07762bc259fc7150c1e395c3d68efd1a82059c71d808715062a345218df115022cfc6c48a6c8dcf1c545478a5323d6395c77e8d4102ce2a7c4e583a9167e29f2354c6df010211b438a85870c4a2bec5c392ab120621640b78fe502520a443f189a912ca0db43d288032a0a14dc81f8da30ed2476441a8b39287217246fa904a88db1b7c312808115f61ab42c8860f170e1aa40d786f70cde259c59186870b0e05b404281e321fe44d415281b903324fa40a6877d0c6222dc34786e710f223544018fc71372105c19b8c411c76510c9ce915f0b660b7449994d512b60e941da846c93732a0c9058a888d531b7c4b3862501022bec35489b9106647ac92790551c7526e636f86250d524fa460546a98eea020436f85870c4a2bec4b392ab12061aa442c8fe5137204a41488ee9135251ec82a8965003a0e2c38183a5233e1cb49c5820904e243dc90582c5058e13dc401880f17b6111492d4d158b0e1ab4357859102c623f4a2b4cab8c4a4fa45dd49fda57e1d3a354c6df01024aac48186a9027a4ca2354c8310b2e2d4435446e78c4a409209ec8910fce10cc45941299aae225c88540818102189436f86ad170e04a410a824d0dce32ac416930513fa120409e4cab8c4a1ab460588d32812358a373c47702de05a4a668d1482531b7c0408c0712ce18c434780e50dce19bc9a69477299e04a45178acf074a105c4e08e3b056e1f1ca6a92d482534d34a3b92d516460e9420b89c11c76382415b87bd1f2d039631286ad170e11dc0b888d3294623442f288791072193432a82ef0d0e0392040c0810c4a1b7c3568b87195604a430586050b3a358c605882f281e33b40dc86f911a21a1c43c902299571b7c4b380810c4a1ab42bb86310d1e1b9c3378687195651dc9a68a2f159e2a6c9508cf71c76535c85d4caba8ee4d3438590bb19561ef43df8b2326920ed4a6a46e78c4a1b7c3568b871e8e53dc9b5864d0d8e06e443c88d481031b7c37380809b1314dc07a8d891ef22c9443888750c3e203c3b38b2d161b114457546e7970e05bc31286ad0252182c302859d281e1224a064129970e512437d86870da5020631286df170e1ab40b7812915ba2c34a678081145e2aa45678a9b0cee108419a836501923e047a3868712be293c41a80f50766203c7bc86e69e8f189485090290c9d020658680811556020c54940818c4a1b7c5c386ad02de04a4586896702d205c4318868f1e8e0a940404129912e0d1c7ea84870bca))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b7c14f83db01020abc44b88cd0bbe179404686df267a43e437d42af9136359c70f429f87b60fc4157829f13562a2c3748a7911ce12040eb8be510722c9c1ce83ad098e0ca45324b2793562a2c37488e717ca20e44018a79067a1b7c5938a65046a4d841bd858125012c9e4d58be51072120454586e914f20cf40408ab506520fec6338c21149d239e53c833d01022ad451789fb1536239c22384a381422e3c7d986c119190a7e1f882af09460f6c0408b071dca220c5e6936b0dbe07440408a8525362c9c5f28803010236a436f829f27d92f365408bcd15293b964a18ee521ba493c9e4910a9dcb2a045e6d3c914dd2c1e36f8c070dd247824a1d29b21ba2a52251c3db07e2020415784a30dd2493ca00929a8947020444d849d0d1e4dac25143f1960e0abc36f83f113562f344a18a9a979b0fc41578b0713561b7c1c68a7907b62f345678cf7159e020455a8a2f13f6330e1d58d6b19852656279809c87e3265415783db07e21b7c7728bcd12862a72772c2af160e43024cac2af07b602041f886df071a2c1c45b868f218217145e68995156d2f3636f82150c0a508c416886510da220c16386fb0d5a1abc0c58ee4932b28cc4ff939314f619cc5b6870b075642c483f8539179a19a44ca80f906e2241c40d8f62a183020494d9329025142c604990af1142227c21186c111e942be3de87bf11e93d8e339861320fe3d8c29c83730cd10fc636f838d160e020434783f1010642bc4a1c47711a2250c46950af907e226c97e8e57a65229ba1f8c83f10720fc423b88d2935700540088013135536161818d649afb1d946c2884695db278457695129ad71f1c8be4cc3812619cc30988f5191a41fc4398539228d2f36a2f866915db06ac36d49fda15e354a1f8c3d52536004400a80130252478400e802713561c2c402876119ee0fc21f7c67315690f6e15783ef01021b7c4fe8aed180e225c374935707b527f615783ef0dbe27f410a8b0723d61814a11882d10da219444182c70d5a4f443574b078dbe05bc9e7933693fb1b7c1ed8477164e234446991eb1287220c2f286ac87df27f424982af0dbe02041f78943222e2d9c97543ef93fa1b7c24988d1088a47c440182af27563204a17934307de00540099315025225940138761066a14ec29c924887df1b7c24988d123e21794356933d10fa0fbc45749fd8dbe124c468923503724ea443e8b4319850f6e56a8ad1100a1c2c5018a3701022ae454f868f0c261d8429d85390ec627f454790c107b527f656a8ad1100a1c2c0408763045a2a7c9af8ab90ec24d3450186df0d1e0f541f88a7d112e121c7ea834722962cbc41c86c70736177c081868b025a1bda1f8c70b0ec614e429d861310ee41fc4a0897707e123662058f1d24e516ee36f91f109260bec46842af8dbe0abc259c897091a2342157c2af09661b7c0e885bb13fa2b3c417824d11a635f417688d893fb1a3c04086df055e226c25981d10b7627f45e6824d160d2f3644d8e1f105e234c176886710da1eb43068d6b0c261c2c5b6833d150614dc889951293fb2adc12684a291b32f3443345bb855e12cc040889b0dbe0b4441f8e1f08fe234c40185bb156a27ec5178a8b14f20cf43398613210a21dc81d8ebf0e1e241495f828308b648ca2ddc6df055e226c04084b3107e387c23f88d111061ec436f9481127512ce36f848911a60bd4468888507fe1024417889711060abc04084b3250e1ab42db86f51b421a2c2dd8e57156e29eca918a508b772ad453c9523149d12ce15786df0912234c17a88d1110a101c1ff818f081220bc44d88a10f5a4ef49cf9438855f1b7c15784b30b76020457645bb811e38043cf44b38dbe12cc4a142af8dbe122446888d3110221e44418897105e124c9c8825115a21c2c53e882f15aa280c0408ab910060b449a68e2d0ec214ec2dd93bd11b22b2c9aa89fd1092127463e82af0bf20c3c4a889848b771b7c24487710b75124e44188790dbe124a813ca23150a49845394e1fa5fa2bb470f8a6f14da4ec45d14e1f8c2619cc70f8a2f159e2a2c9308a9a9c3f1c2c5b690271c5a0cf43d88805279a2a0246cc6732686184c51b8ad1153e2b5456589fd1f8e23648ec8b71075631f470f85f912fa260483f90b0a87321e44408108991b184c3398c470e1a1c3c97480791919395e36f8dfb0812395a9e6cb7127994bf655c8ab5152a020c55b4757908e1d5c8574d6ba5fa29ba1fdc1d307f51ba644b86e91ad5503e4178e78a5f74bec31e518782ba079c1f34ebfa0763afc8c352bf867a37548ec8c8f257e2c2411e845901ee0dfa8bdc20922f5503611a825ca627111c46042a7867a0de407b88e125d2247c0ae82a69c7f0db444b84871c7e4c4c09453fd8e0633529f6cab3010229cc19e8b351c7633643d6887714be46945b1861104121ab49828750a7d30e9453d52e991ea314446f92bf01ee3e2289bc15d07cd00d644b848f25d2004401a44a3950a44dc25153d182d23b929e6d0af108d4eae23b88d1203f21e45e943db90ee0d141a1901f068a0d0c46d8009126a25ec636827d07b63af411f5399857a0a729b5c70b1c993d8e3b58f6306ed4d7e18587b510914d767a18849108e45b451653298e163a5297bc20902114bae92c929aa57f359458480f713614aae19e8ea8a5432a2c2238a78a53300bc0158ed0a4b3) (ReplayFast.packedGroup 6 0x3df26f3ca27006a28ea618c6152276227c31e82b9030a16c4628805712e2267c70f8c3106b6379c2518876986300140558c309c3f185431e84f51bcf18f42d88b1f09262c226efc27d07c136a620790ba9b4b407401a8b069aeb29bc8d38a7c9a8b3d4c8ff8ff89a0b39dc53e4cc39762439c1be4cc19cc62b62646cabd15861edc55f4c7f955a140c5654c338c164dba5f2ca7508a62a5a583c6131b492bc654f86b9152914d611a8535101e1da251ec24514792bb685f91f308011a9e94186a7080128762b18a9d18de29ea4a1c34d2865240e3e18a1c8dd3035c33f86408dbf341453f46a7869e51fa2ddc5310a6a2ba22b3c33516b1145e43b8fed06d60cec584841f18a1128e88087110fa1124e7f683391a1a1f4220dccc1157507660ec8b5a87e300d400740b39da202ca1bfc08f01160c7413a8bbd097d0c5e1dd833b231d0bce657821121ae1c146198c85059e0d64214887711ea3b8c7cb42df91560a9e2df86fe853f177c2f586fc850702ac0c28b02842b26dc32041d19c762a1a0d1c891182e22ac0ca8b8c82e71c1466a416d833e06741bc4153959e29ec5649255156d03963398a9481032aec7408acc806b0a7c36f9071053e00d40b686df010203942368153104e0854a6588cd17ca11dc44092712239054e36f846d02da020455b8a7b164e43fc86e848103ae2a34441833d226a02dc6a294391d162b22072c29f006a05b4072815282db1b7c44b8d070dd223344138b2681cb1b7c07281d1010205b441388cd22ca234c440888524e205cc89a94ff177a124435782f3276e059c3d69195040e08245ae8de682e71f7471b886682db2adc51989ff153a2a341bf8a7a82a71b7c14f808105be03940e88035116e1a3c56a8ab9146e280c8878a8f18d62a7c53e9447104e184c19e83ab119a22042c392710a862b2c1d48c7f219e1c0c52980f9047a2dc46f68f5527dd039616f86df120638fc1f88827119a4594440943f255102de16382cd098900d614f8035062e03941538283083602dc94c88031e8635a40d140b7853e020401a8317166a0a7c04082df02a6220c36f868f107e03940e88035062e02dc236929b226a075c1418a73067a39742c38fdf0d5e3a3437c914902da183c2b38e290a2e2774116817288370a9c14186df0d1e020407282df006a0c5c05b846d11a62f94222858725360044009910b12ca009c309833d10ee3afc386870f161203dc8b08ed085071b7c347808101ca0b7c01a8317016e11b40a98883054e2a144f18a17271229b492781990902075c5f2913510060a948ec8dd520720a0c1ce8e5f0646131a141c67311ce314497483411611054e34780810dbe039416f8035062e02dc153877d119a23448f790dd100611142c389430c2619cc92780110026442c4b28027067a21dc386870f20763afc6b58905257e2c2403b81530506106a18bcd07160d0a9e36f803501ca0b7c0408ab9221e2a3c6358a9f14fa402446888d31106200c41991eb0332075c89a82a7073a500a153c2a51baa476419e8613140628dc4738f1d25d100d616f80e5054e127436f80810d1e02dc44b8d070dd2128c468929b00262bb4309833310e60d0c01a839d15e10a9e24e86df010222dc347910f054d039641f82df0dbe240c71f83f101ca11dca5f940a85bf1b7c8f882df092616ec46883170d4e2c9c64691e1137a21f49038e5d0f224b5a646c49d0efa1b7c04084930b76161c4688445062e0744353924f25360044009849128f60e2c20583b5036a4a7c39d8ebd094a08249c582ff079209da353d1f1246a1a9c9d44317862e495c4584c218c06377a5e6c3b5153d2c9e00a8f0283471df445b868f082e40e40d14af1a53210441b6877d174640ec6b5809323be46bc3398b7111ea381c6288937128a35942258f5a95db0ed4576929908221df445b868f0126477c0d1d03b0c2619cc0d18ebe95db0ed40408a230d1e2e3c5d1903b15e1239e8b688e7108d128e3cf889706da2a144f18a17151e4e249278673094606649138803142a0ed48b58aed10e635ac5b88aff162228b44bf915a95db19cc8ec8a1522d619cc9278199142e278c45b8d6b10ee314438789911612426405391bc8f3f20cc3cf44a3942e22dc22288d5100620cc9278199142a35ac0498c51162224444c8897f08de01ec1828aed22b50dfea50833d0756128a05bc77d116e0a9c05b8a6f14da277c5098a731ece19cc208903b1d7e024c6b481a39322241448c88770e1a1c3c584915f03463dfc0a9907a816f2c9c5408a1b152a279c3098673067a21dc81d8ebf1ad61c343878b0901ee3b4405b89b106fd2c9e8138bcd067a2c9a5e6c3ab179a1044223903b1aea31fc05083e107c607b405783f6979b409c593c9e3142e0aba153ca7d18d62a7c55c8a3714062a3c309844707560cf48b590cf06f208f411d80f901ee43447fe8f5518c61d948ec82a711cf16c48eb43f18102240c7f290ff23d64a6c00a801123c2442c4b28027055e00721edd16d0bf10abe67b8cc2853f0fc436f829f03a217141ed808111ce2ad454582af180e29e4593833d0c2628bc4fd8acf10ee3afc81d8d6b0e1a1c3c58480f71da202dc1bfc75d26320dfa473c3f10dbe0a7c0e882af11ce2c9e416940911a5239e1ed83f1055e239c38586df180e3932473c081156e1ec4a5242af87e2)) (q (ReplayFast.packedGroup 6 0x2bcc7b88f6d0b6635945738949127a407441f902719ea01444a94cf5930e16cc6288cf50d89409e30d86cf0d46199426a8582a03b22dc00a80130022007441d8cdf101a2e2c8e1501b8b6a47ac00f91e10026005400894e4965b2cb407a887506820cfc804d0d10cd13fe645b88989c6b2da42da91eb003e47841288015002600444b2802723f63ba4222845708aa114c4ea8391073a0f24801842115e6020c7b887bd0f7e3594628894912a7072480945b5916e007c8f091fb002a004c774801112a6275471a801d1ff21114226899323320e6c41d880d11761b3c4c485b5171626aa7fcc013002200548c58e3592a6007c8f091fb002a004c77480111fca2fec71a4fe593aa11142268993233244cc43c839a9c6b007c8f088b716d226ac3ec83b51c69254e00f91e1116e0eac2298b691356254c59387d9117a200c71ace351f472e8474e4e35801e22c443384091c69254e4a991e09eff2bf4459436f8c1a1dcc2b9401f83460054009801112ca00c401391fb1dd208a49688035003e3a74885861b06de00741c583a510ee1c343878f7f1efa08244d48fa3200603d471583170cd23e2436890d09f471a2c6024f7f84524b4400a801300220e2c01a8e9d0c3621dc7bf870313453dfe11492d106de47ec774801f2216004c0088015003a0e2c01a8e9d0c3621dc1d281a30c360054009801112ca00c40138ee90e1a3df44d4877104e60f2c80180f5251d3df65b2861b186a14dc68886d11c7d369e71f88f18e1a3d221b7c36f002a004c008876f13461c0c11492d1006a3a743a5c61b0a530e2c43b436f865208a496880351d3a186c8fd8ee9003e442c0098015002200dc018827504e20f2c80180f506de34444d4436f8c1a15bc437874927ad08a60d18015002600440188ee9045226a41b78537065214a413a83c50796442c80180f51a92368c45c866a8a5308a44d481a307e23e8a114c22900260054008803700623ba41b783290c1a1dcc13885730ade21bc342874b0a510dbe00a801300220074114836f1356203443f887d002a004c0088cdf117a1b2c3678445131253ac8858af71ff10dbe00a801300221c2c65a8c9b1f762da432e844510ee53ac1b7910a845322dc00a801300223dfc11489cb137a20f46cf801d19be1b3c7f2898884533dfc45b8013002a0044774889b11e208a2294c5c10a5108a601894f9065218343b98271225608a2478cf7f1b4e3dc44784da78ee2004c00a8011135632a43678989209227747be82ff0652007440392c491e33dfc3b888f11d3a1b3c45d8cdf1006369c59348f18ee2151445b8015002600444b2904913ba3df417f83290646007441d880d1ad6213447888490bf201ac3e4897f02ee2c427fcd41313253f9600a8013002226f45778bd31bc249644ee4f7f9352068c7bf8fa39b363a727bfc9a90a6e22dc0d18015002600440188ee9001e3dfc593832904ea0f141e5910b2006363c07a8d5511722c927bfcf710a6e2594013880d19be2c948ec88bd0db238fc22294eb13a93df600a8013002200c4774827504e20e741e283cb0412442ca1e90029df32c6c4574d4d86f60df41a0833f2675300e23e83908347068c0098011002a353400e866f006247ec339867b13ba400c3128e9d1e1e300c77c4f0f81c6076c0a14c038cde004c00880151a9a068c43e867313ba00c401b950513321894445888302ea01ac6018f0323d6195c00a801300220324928838b06ca46f42048de923c211dc2004f03982e0b344554c038026004400a801d10fa13cc28f89a3167626ac87b8bc195fa22aa4ccc6071c91068e6018013002200546a6801d0cde00dc01891fb2a0a19cc33d89dd2006068c78181df271605245e083c70192038c8858999066a15b41b386070412085c03584e711263c3c2b8d38f1355068e0d1910b23c2004c00a80110ce62774a828c031a9a007433783351f0a268c2b88f6315ea47aa7b1c8910ca115c60648365237a102460b89ca8347478433d900300260054008867313ba54146a6866f006e00c40d183c927163e144d182170eee15c42798f9e933313cc28f91b31345068e33d900300260054008867313ba54146018d4d003a19bc01891fb1dd205241c881c503b6111425392dd095610244e582ff061a22440d189990c9a22cc136851b15fa0b2c3fd4c0398063d6e1da91e09807004c00a801118062664781c66f002a004c008803123f619ec602900298070e743378013002a004401891fb0786300c8014d4d9e0619bc0098015002200dc0188d4d2a0a3d4e306856c9a9b13cc00a8013002254143b68773134635349c54f03aa0a19bc0098015002200dc01890c88347147c44986850346195a77ccc9725a13b963428f849d1b1a149314e8b802a4664008801313aa1c5474e91fb1dd22e8445d844510060e6c7408879101a2c9c3eb87a316163fbc3aa876f04493a0644087e3246d39de30a800c9cc7197c4614e5f8c3a406a2dac011002600544b2802708ae115438588bb0dae4d7c3b191d90b6a2b9a5c5c03525a222144418881088a2f441488b8b00d616449964b8b806a4b440b48b8b279d393644b88cd119e1b8c8694e3f81ee2ce43b4876710223be271bc6871c3d26be4f289af04d9035606a863e9c5301142ba462390ea0eec1b24621866a21dc6a483770c4618847d14e1f9126) (ReplayFast.packedGroup 6 0x4a611381290026005400882371396223c0d3938b22663be42b8801c844f004c00a8011046e272c0d181a72716089c4ee80351d3a18543908965004e264c6f091e1077e1cec1d3838b1d9e082c27988770c7a1c3435b88d8874f004c00a8011044e277411b89cb1bc200d474e888f0c2a1cec1c5820910ee1c0438587550fbe26aa11bc013002a004411389dd006a3a7435c85b500260054008822713ba00d474e81a3034e4e2c89d9131030a1ae444f82b912ca185431e85b11c0e26746288973123223d44b58721004e0f540948723099e41fc2848b6d0fa214d42c14227846e47ac1d380351d3a005400980110ace275430d85b50d7a089c00a80110026264c8f08411034e4e2c1df80351d3a2594013873b0716254c767820b16da21dc482870d1d4a457a113c0351d3a16d435f86bd002a00440098993034e4e2c4b2802723f63ba41138c031bd20f1c1c58ecf16c60d94801887711ea082c06585648b6b005400880132655159e00a80110026264c0d180351d3a069c9c58965004e11661d682351762116422d833d16ca472c66c43a7806a3a740d3938b002a004c0088965004e04a41d68235074e159c00e861b0cf2200c40885b5088a4c841be8873067e0d04a5c8f488cf308d41d6876310e60dec1bb81a90e1a1da4816883501ea03dc8688b091e16403a2dac129034618c401a8e9d119e234c44186cb0c3630d465f89a90cf23e122b3c715112600d40d380130fae209c4f8943f23b90e9e01a8e9d002a004c00889ab0e161d2a11bc893034e4e2c00a8013002208dc8f08567074e264c76589ab271e44cc5934567802a004c00880351d3a04a44c98ecb13561c2c75744f99d7a20146778cbc846f005400880131602069c9c591fb18323b8400e89ab100a1c2c66d89d508fa4932113c39d075a300c4ea41a7844e13e400f91e10b6a4b4400a801300220e2c86f80351d3a0944013861b034e04a44c9873b0816335c43b83650152235a0d3c227003e47847c6823d1a9216d49688015002600441c584f9046e139c0d389dd006a3a740d18965004e3e045b28d651672254c76c89cb1d9626aa27cc01f1eb508de11385b525a200d474e801f23c200540098011046e47ac4b28027076a0e2c86f8c2708422bcc05086bd06c6413447a832f84223b8c43b42378026005400881a713ba305c2da92d1002a004c008838b003e47841da81a3046e00743908227006a3a744b280311dd21024936832f06ca1294253836304e20324182821109f2400c7b6810d038e186c80444f9838a00540098011034e27748fd89d90ee908de00a80130022069c4ee801f182e22449b98cad1156264c6c189ab1ac21c144488721002a344c92941f18e0a159a0d3c1a3003e47840f883ab0b6a4b4401a8e9d034e1aec35b8615044e094400a801300222594013838b1f1a352486f88f5125e08dc1b3864103ca086c07b89b6846f16d496880351d3a069c35d8015002600444b286b7044e007c8f081f107560e2c86f8b111246352435c89cb01ae18ec61d84a708120d8445788b1111e1eb439989a283e316d496880351d3a1854113801f23c2094400a80130022009c0948993076a0e2c20588770e760d9486f80d111ad069e2da92d1006a3a7430a8227003e47840d18015002600444b28027034e07c40948993076a0e2c205863f01b221dc97d863d0e76437c34d84d303d6168c93941f18b6a4b4400a801300220e2c2da92d1003e47841d581a7006a3a7430a822703460054009801112ca009c777863d10ee1a6c269870f0e06437c2d181f124e5069e2da92d1006a3a7430a8227003e47840d180150026004401891fb034e27540948993076a0e2c20581b50c7e400c06483c9221a05020d3c013002a00442da92d1006a3a7430a8227003e47840d18965075618fc31e81a71326327419e8bb10356029c43b84d30d9a2baa0d3c1a3003e47841d585b525a200d474e86150c7e089c1ea8237094e12940bf81a1034e436467841a78b6a4b4401a8e9d0c2a068c31e801f23c20eac1138015002600444b2802709f2069c62888f5123235943918b77099e41fa27cc5b525a200d43668e9c846f0f5411b81a30b6a4b4401a8e9d0c2a007c8f083ab0c7e06141138015002600444b2802703e21b340d34237803e10748f041a78c2a18f427c85a30d421c8c05481a7123a246c46f8ae720fe08dc1bb41f18c7e061431e8965004e31441c58f8d163e21dc0f884d31611089e2da92d100260054008801f23c2089c4c98129089e114480d4ef99df222aa80dc5b525a204a400a801300220e2c00f91e1076a00d474e861b0346259401388770e1a1c3c5b28ae711b62e8e07b928e844f16d49688015002600441c5801f23c22e8c4e5844523f63ba4113840b112e0e441cd83c916024c9a5d1c5b525a200d474e861b088a007c8f08251002a004c008802723f63ba480d899328f210445d18391073a0f2439d838b20060adca428876a037007c8f085b525a204a42278451003e47842da92d102520eac0d180351d3a004c00a801112ca009c5b28d6512a538d635e86a10b4e227a4a9c965184e0e2c2108af30d7e1af41b182b718a116d600f91e104a2068c00a80130022259401391fb1dd216d48f58e351356406c222844d08ae1154229899313aa46641c8839b073a0f248018c270842))) (q (q (ReplayFast.packedGroup 6 0x259401391fb1dd204a4968806123c204444ea800f088a113422b8455132646641cd8031163a262401b86d7120e261409e89cb1fca007441d90b5197a2e2c2d689ab17c617e209ec12925a201848f0800f08aa115c00a801300222594013844d006e1b5c573893d1266069c9c58031163a4764816813d13561c2c6368281055a060209ec0150022004c08889d51dd2003c22291fb00c2478409492d1089a264c8cc839b004e069c9c58031205a476422a845712ca00dc36b8ae711b6187c4ac86cb163a2624a5d877d203a4aa441f82a5184e2bcc2b385b31d121f4201bc0310252540a018c0150022004c0888ee9001e47ec03091e102524b44226899308aa115c0d18965004e208440b880d11722b9c4d58b27127a00c474e8e8b2212186c4d1870310ee02c47f290270e6a47aa018cee9002a0044009811113aa003c22291fb00c2478409492d1089a264c8cc839b1102205c4d58803101a2c9ca1f8bd1034e4f641c894bb00624c9403392291e8244f457693cf0d660f4c0c9879927c6050a007c0150022004c09492d1006e00c45be88bd164e0df45d08989001e04f43ac8537188e26a411b89dc827b04a40088013002a4b445be88bf117a2eb41be8ba11312003c4118965004e1b645738b27006e00c409e89a90c1a08dc86389dd0d16311c76890030e1e1c3407788da827b04a496881a7271601848f083bf034622f44118bad002a004c008802712ca22fc5be86d911ee249c5b489ab174226246b286cb006247ec29490030ae227745c386250d0e1ab478785911f8604f44e54571877e45ac33881cb18a20c1c255437d80260054008857113ba069c9c58061034604a496888bd06fa1d7c088882310062df45938bad117e25940138ba10db23b444c488f70162003c48b80fb0a5226a430692cc8ae3069c9c581a302524b4445e837d0ebe21d400a80110026044441188bf16fa2c9c5d6803712ca00c40138ba10db219a44c488f70162003c48b80fb046e26a4294c03b22b10df643981a7271604a49688767002a00440098bad117e259401385390db2159a088c1a7271601848f083bf02524b4411a845306fa448c439896f17e101862948013002a004403089cb0ae2264c21881a727160ee409492d123f63ba40888b7d164e388443c93470e75044629481a72716004400a801300c2272c1dc91fb1dd2111435086a902211cee1d389d48d530ccc19a94de8d4314a40098015002201844e58879137914a600a8011002615c44c981a7271604a496889ab1a96205c91688bb0a522da22b8c1a72716004400a801300c2272c1dc812925a20cdc08889ab009204a45b492d082233b8483989dd1fa2268a030c12925a20054009801100c227741c58013002a00440d3938b02524b444b28111117a22fc5b48803101a208c4d58b270ae20eb411a932106fa089c4398341067e3d240d590d08ae322fc36591fb002a004c774801113aa11c41d394bb110250fc9548fa28223004c00a801100c227740d181a7271604a4968896523f63ba408888bb104615c44ea92f320060ee406b8fbf1992184c2a88c711ff915c609492d10346044445d882300260054008806113ba259466483712109044600980150022069c9c5812925a2259401388b9022219e4294c1ad07aa127400a801300222594013846712c21b5c03e41118346069c9c5812925a240b4088896b00260054008806113ba009c8fd8ee9267208cc231876313aa21c438692f311be400c1dc80d1163e403c32086c100761422088c013002a004403089dd034e4e2c09492d1093a259401391fb1dd20ee481c838b07aa044429488bb035a15c4119846305ae1d8c4ea825910e24bcc109900311ea16d63608c2c8ae325744808467046a139a294c12925a2004c00a801100c227740888965004e208441188b923b624021c5d039034e4e2c1dc8015002600444b28027132637a40248fa71cf622f2088c12925a20054009801112ca009c45e88bf175a208c36c890080c3018419a81a7271604a49688061075a044400a80130022259401388772642118c1c544e7979e20842e98768871739148e48f711201018608881a3034e4e2c09492d1002a004c0088965004e47ec77489d500c20e2c44088791ee214a497990031942159c43b870309ce3a344d48d9b0a6e00ec4c48553001e3b4a2b3c87306720cec46f8ed51202208c3b14529802a0044009863113260cdc00a80110026264c0d3938b02524b444b28de9077214a21c5c0150022004c4ea81110c62069c9c5812925a225948fd8ee907720e2c43983a7132637a4294c0491f4e4e747678c411c760d940bc8780874f11c48cc839a871721dc74b8333132611c41cd4061802a004400989d5022247ec774870d10ee0ccc030839b08e23a5c4c940618e1a001400a8011002604a496881a72716068c01b89650062009c440887916e214e48ec8fbb0cd248343328803101a208c4d58d5d0d961b3c5938989001e1aa411b8bbb135213cc030422790ea21c466d88b92641044643881a7271604a49688015002600444b28f710c3e187411386d90cba0442113c1290022004c00a861b1312003c30e861f25a2069c9c58f7110e200dc4b2803119be22fc5938227135208de34290c8844f14dc6c8876703523b52094c0351d3a186c00a8013002204a44d187030a51) (ReplayFast.packedGroup 6 0x14ec3c8c75f16090c263398613174a00b44068b7d19be3d0c4738847109206b41708d65120225f462889370bf20c2441a85371eb608fa315c0350fbe1f5c0638efd02ee1eb431589ff083328cc56a8ad7156e2a34450889f08321b046288d13223a3acc6c58d648e93059c042462b8fbe00d4063868f1dfa05dc3d6862b0d4b2a1455c8abb14462034423889f20764cba315c0350fbe031c77e81770f5a18ac50b8a8f1522203445d88a11ad621243b488bd0562321c7ed462b8f5a1f5c3ef80351c762b645018a3720d2211c45d87650ed222f46a884611aca19cc8b685371eb90bf62e38768848f0a5400b80350fbe1f5c0638efd0f5a1c5443c88831132091c103874928360bf43c882fb05de1acc0c7818b098a266a17ec0350c5633f492290ef0ce6266c23c83c705fa0e4417f80e91da214dc4278849198e17bc40686cb17362aba315c08b020618ac23c899a8c570bf41c882ff073a22846ab8849101a4f54548455d843e527202dc6251126166428c805a83eb424455c40c78aba1b2c77e8169006a1c5437086dd001e0a5c59786a50b321e441a781f517a239ec7da8409177a18ac53f9075010a031c07481071992362455d5075a93648e2315c55d0dc21b7477e8169001e2cbc365862a9b131a1c8504b2f965e4f043594b2fa6ce4b3c5a8462b8b321e641a78ba7080d157677e8169165e4d9c69c86b10b2e2f643ef87d7170e1f84943819321261024222862b0f5a1c5483a86f90c1e15746c488a1239d4476309867317493006360842119223594518892119ea072a1a7c34d069d1cde20487369737077c600495586660cdc19a8a8d14f602fe238914d13d210c472c84c1098623cc4aa82bb00d62f4c43c8b9b022e02fc042829d22821f94291511990e2227c319872a99070eb433c9241190603e443888732392318c5878900a22f0e9419a9113884e3854450510f8fe614842e1510d8df21bfc371860e935b06544d6510b868e121c1c688cf0bd61b1c41c924d05ea1e0c2038435017e05d2881d2f5153d43fe9e28a54a1f71f2487d50f9906220cc0074b538e322d4a87bc4ed1569434e2be927c8dd328fc28186e8a19f04bc1c850c9837e4aba860c61b14e91e5e60b87971ec542fe046808b107942ee88b90b1a05e503c09e5099866e296283dca97089a2a1a838c0c7010940be978901d8406234280dc8cf03822332804ca831af22a12080c337152100ce0808032a0070be417588669b5336a481788da92eb285c4f1807c8b9f173c140894512ea01f436a8c3e9fcb503c7854fdf864211fc2634fd194ca1edc531481f87760e947428e83073a207a174c347097e0ba415d83fe85d30d1c19682e907fd207e51f81df1fa23f7c26384c305fe3f7c162832d1a7e207c7f28a6b112e233a7f2cfdf14ce25b452c834708620e4c53493eb101a4b145324fdf88fa11c4535896d14b13f4651f81df1f7a3f447ef800f08f603fc26183911fca1a2c3438e430282039e0ca80e7002e09227f2c1df218a4aea7efca6903be283c30286ff0df61a1c36586dd0dc6420c52f8a6114d61ae434e869b1146227c5d086a90b4e069488f4fd183be3ef47e88fdf001e181437f86fb0d0e1b8c2f185eb210629ac91e84c30cae10c43f78a59040a0cdc5b68a649fbf10dc9124fd183be11ec32b860b0fde1bec90e88aa9f7b0c849864f0b912e301c86e8f0a9f53225c23e8c0721ba233c37182ef001d3e8e0ef8f8d8d161bfa7adc70f10ee07bc3b34f4195562aa4a348dcc9e171b8c00742038dc61b9400741f583ea48ec101834f869e0212781c1bf001d3ba64a490128dcf2194433860516161b9c3d34ed3905220ac007414f829e3f7a28bc30106ce0e141b5833b083e43a21d8c3b1042e1c0c674872f06020d9c2d884fd10ea145a767c88f1f7906ce3428da4836306cc0d8839a9d43203c9ba884689f7236c27d8b108e3f1c7c55d4e9d910e1e942f287a89d1b07040074e8b878a2e6a73dc4831f513896071865089332aac5568fc5154d083e1078400837310141ff81b9093137be2458489001d37a6070808487470cd41d14b2f8b0e2cbc0424b858e6a22844518a390f9a4a52315c62b170934e614c92ec9a27208c22f88bc80c3120423f806099df220c88b4cbf8c52189c042887d110e147c6c44c718cf629425ddc52100d52e7e5288681156d2e2e4508ac296ef06fc8dd4b6b88ea0ffa59cc475001d18b60de91ba811318b43158084810f186c9554085810a0224043800e964f170432a4b01888a513a576cd45289d27c62db87a293bf058c35949dd8c5e2aea4eccaf315b1275694384750989272e0ef868b1c4926a655d86b91589268e37d86f90c1a1a324c9c3c71a720e524c4cfb122322b9a32bcb830985193e327887d0cad25be2d58d5292cb130c26388f316d5255615d832c86df1a2c021836e92a71af445248d98d0e3d8a428c21100060e141b181851d411d2e5508035152d1cee015802d18e6277a354c8bb05ca22fa350c3cb173d15c649988db02b2457a1bec771206508de00786e32205069e30a86cf298d068e58e8a7e8303210c256413d891e003a088c851119e17ac46840378b821932018c64d0ca2170441b402791223c0a00ecaa70f5e2aa200acdef1565004e36087bd113d00461b38363030a0ae44aa400f834e4e2c00a80130022)) (q (ReplayFast.packedGroup 6 0x224c5478a8908421c0c4519061147204c46c58e3fa35a098a715c1831dd1387e540806315220ed43098673091e223c544870316e21c0c6c58fed10ee0cec63088dd942e25d48688939047e2f0a247ca91142e278c5478421184e52ac57980931ee2362c89d84551801098e39a950880a7018c5408a8d076a098c54293891522285c4f1848f151e223c5448ddf0ce644747f68ddd1b162b9c46e80530f86141479684fa9bbf1f1420e8219213d362e22b8d8a9bbb205422a88bc91bb2c44777946306762372247ca91142e278c67b8d6b223a3242131c89111262a3c57a8a8880c72a04536887f1b662a34031808f0116123468384b3249a2a2c36580e919922a144488083151d018e5408db3151a00d45438a6d10f2285c4f1820311a2233422280c7091e493c2e285df28ee098c37d86f5038a1a2c34290db14862a140bb83c10d6e12ac0318a2c84c7098c542889126fd098e5458a8d142e278c04e83eb04c62a3c4478a8900b232ca6d9ca6d10f2503c10188d1119a123c416924e986330c48984da989fa140c6d38d89142e278c6d48fed21d136a615c82b306c626d49a04da7867603441b34d8990e221d408a4d5d818e341c80e422f951e0cd41dc8251111e48245448891150a285c4f18d5d20ca0d9c1d1818501a208bc3968f051e561c2488090e905624d02117ca8f11222a14128888f24120ee419a836701a235740c28a8920ca285c4f180110f8a240c83c9101045e43a43974d5d911e48244e04d5b982e411c20487ad187113ee7b0872d0e56084427d4d57900a13b2321c5090c85353619e88df11b6240498c8dde84434b0411080de994b1a1c328834b01bd2ff68df91b6975703e471f4621874a18825c3c67321092d4e78e8baa965f19dc7be4b0d8c3a2c32596c035221514fe45b853e960b21cc8e44afb8e063a82570c1bb1e8d280e00d8b52874f0db41d349df82d651d2314c3471cf50d2e3138e1e82eb189c1a54165869205d2042c165010905ae0b5808481bb037404240df81be02120b8c171010902f605e8084869718a4042417586960212061c0c3010902960528084803300640ba4017802e05d2081c01702050ef61de90fc91e32924525913b14a51a965788a968b433bf474e455da9a244ea123c7df048e294c33d805b1586186c3eb8ad5146e3bf43d68c9715b22d942ae8a7d075e38ac07a8d110d961b443348aad0b422a7c47886a4933732fc77248f190062044469844516591a960ee87ad0c57211c2f786fa8b4314b452980f5146e280c0bb85a11a9a2ae43af935c8abb1f7c3eb8ad500b62b0c77e8247192e2b64529867b0c3628dc50181770f5a2d942ae86671a2219a436586d1155a14b46038a9f0b422ae49ae880310223f54573862b151d1686772851f197e1a1453480451b66354a2aec7df048e294c07780f30cf6016c5618b650c361f5c56a8a3714061eb464b8ad90b42211c42491d90d4a2b9c46d870f15fe1d84331855c8d4b0b441828203180e2a7a2aec907130a15722d0c8031c9915762fc85a10b561a6a22cc40b1ff5091e3ef805b15861f5c56a8efd0fc21eb42ae899b0d4a091c345845914fa325c3f18ad888b32b5455685370c3628dc50188f11ef9091e074849d03b62b5451b8a03048e272c53489df028a0e741e38a7d01f208d419a867906ee11646e849df95aa325c56c8fa30bde180c427806105fe27124cdc66f18d619dc3c88aac8d4b1f7c35286870d162ae4a898aac8fc7341c78546a59dfa076c3ef805b15861a943c88ab929ea331a3c8c0e30a3e193a352c61b1a222ab22aec1db0c3605dc3d6855d01c61a1c327851f155a19dc29b86a501d23442352c0e30d0e193c2798f0f0072154a2aeca9f0216186c56a8a3714061c8455c8c6b16ca325c56c855d14fa1a9466489e127de1994074868b0a72239c53494871aa620448b685f90f2225fc0d4819d0fc5239e0218ae08fc72c441858d5a8f23332430d8ae71aba25a47c786410c7e1adc28446a594fa225c5b2861b146e280c36586d126ba200c4088ddd1faa2b9c2228a8f0c5619a47ad8d5d000a05640538da90d6e18fa315c5390eb221dc1a1834511b515766358b651572186c51b8a03075610649ae8811120223b42ae862b1da21d7c6a6462b96ca186c3318da68abb0eac6358ab9021628dc66489e127de1994074803f0d1614b41ef8ccd14d2010c7588f3b0285106636880f919910f3e1a78be0861322ec82b941c8317064c0c58d38848f07747e64237a8ce2b620fdc0c901d2051a082c16126cd0306060810482cf53043338c3501ea291a070c1db2219031e683848f046d016e18487df0fae3bf4063805b083200d43d681fb010a059c0708b8721421b2c3778afb0812228466f8ad883f71f8c18486251cea053c00787d70fbe3bf40639049112633f420c83f1006a1eb412381fb079d091e77e87e30612189473a862b029e003c4498715111a157412343cf808e0d243528bfd0f220f3a352c6a528351e4618e92b28d4b0d244509317101a25b46528f4313c619e452c462b8f32277c94844198f5a4f9456a4309806a1f7c3eb80c70d1e3bf40bb87ad0c5600b420c86a50f5a1f5c3ef8efd02ee00d4063862b005a106434786130ce60c245488ad91bce35ac81d8ebf162226444bf88e70eca1b6c0d586692a261e42473cffd13c2) (q (ReplayFast.packedGroup 6 0xce419d8a8509fa237c2b389770daa32a445f85830d450f6606683b907161db4544870304a2482467487ad07e22a1c117836d1b662a445ba8957142e278c9ef8a8b10f6186c58e86cf174221dc401833b0f4615dc351438b845e033412883f1150e15143bb8893111e33845428a8f15021ae496a87e3193d08be06683f1150e1514536838b151a08bc8cf8c0287170ee45368d69165608d463981a904a2278c41f876d15124824381926f21e62f0c1b1895704b2175424f924a8453224454280cd07e22a1c30a888f15121c0c66a8bfc819f183487088a9003d033650b89e3019a2a3c447889115122a149c487030ce608a406784f919d2085c397850507b203646d440cf9cf62a440668a8f111e2a244488a85045228e49c487030ce621dc19d833919aa014c5368f710a8a296406788dd071632843458a42819f278c0e281df1486035c828812309fa033a1c5c3c524060e2c927921d08f61bf430386568717180c14f86fd1b3e1b2c66f8a8c845303345478891150a223c5448703271233540298a6d0ce621dc73d8a9110fe21e46f883b906ae1a2c6bf81df14b2190490184f3184208a2066c89b019a22543188a890a8a39ec64f883f1522285c4f18f7114720e2c54094d1076a362c4518b8512ea241c1d8894f131e1cd436290611b2d0e2e44d80cd112a1a143188a890a8a39ec64f860d1522285c4f182f31ab62a2c4018ed31176075c39840cd91262a1481c8e7b11264e245488a851136033433988bf117619941c587591d29033673d8a911136151464f8893150a3a442478a811ee2183443d8a1713c61b2c36786d9150e25d46b28ae712c216040668d4708ce31445b488bd10ba0a9454588032649123e1da848e9d23208c45e84630715327e5488a1713c62a349d3880d11262a147b88cdf0db2462481c8d6b193d39ee2a28879006a2a1c73d8a891806224c4478a6d1b662a1454786b9184e2a0496a91ef1e1539ee01a8a870c361c843818cd517fa2a3c6d98a8d1cbb48146d54e4d947a3c2a6d5c70310ee36d44e44d8983be1a826adc60d1b3e21947538a5899db36ac4324ce19126223c542862f151d1c9e393912698f70fac31e8b1f21d5300e30d8a1713c62a24449888f150a2a3c33986b91d2a18fc04e80d909a644ec44f8c31084e1f1c9b44bfd94da21e46ae80628e631b2c37e44f981ae18fc86585af07b112e665f8f84896706f4081434190e61d741bd421d842236247f6406386822a2c10e888f15121c144488a8509660db403144b3806a2a1c30a934a86832a2c10e888f15121c14448887f10f21cc454687af06823c2c10184b309f223321a0ca8505a211fc46886cb068228f48d843418ce6285c5368d692109087610e8731151a3784544834108fe022c0478a8b0f5e2ff45368fa9112e39e48f28c5318f622bc25c92e1180531ee9018ce098a7077c1e384c697fb087401a8a870c363784544817315150d0610e8f0b040629b42598a8b0e622a3440285c51bc22a2401a83411486421c345920b150513e62e28a6d006a177c27c922f0682290a27cca8915161ebc1a08a430d161a1c8044341950e186c5458805142e45c41a0874723b245d43688aea8967080c03088d30e6220e210ec21d151633b4546820315020ed401a8a870c36285c4f1870b100a2db46b4833506760ce444b935f19e61d1c8ec88d10a76236c46f8445126a250427c823f217201dc1828f1118f62ff210eca8b006a2a1c30d821d0966416a10eca8b19da2a343658c5305a200d4543861b13c620145b68339066a0cec10e874698a72a045458ced151a00d4543861b077e0c347268b6d0116023c1998d69112e12346ad924d18a62a12726ca81151a2a2c54487af220d387e3b98d6e99db0ebc6b480351d822a1a324c8971ab912461d788270fb232b4324887b10f24edc80d849092d30b3c748478b98c635f23a0c5d705b2359200fc3290c1a1dcc6cf886f176e21740ee85eb1e32131417d801e8e630ebc6b48035150e30646f08a85151238bc54589bd104e21e4972901b25690ebe44b90ba819b439c52183af0c2619cc3348d47142e278c4b480cd0e62190408f84cd0a921422398c0d714850336309867301aa351c5888cc90dae1b643e68255113e228415a8741019a18ec7b087308e830ebc33986130c82454427e81cd124224946b2907f1f11035636180d4871744743a08a8f00a6127450b89e317de40e41c5474183521b64664438b888a014c35482d705ba0b9436586cf150e0e2c1ce8df103be2594849438b8d521b3c54386cb05a218c444a8a8f0e822a3442487ad0f622a2c43e8e5d116e1abc73a852329160e2a3a0c87d10f229b43908a8f1a8e184c318805310fe285c4f1883f130e23d402b899f1c3e1ab435785770e821e2c5458857071633b46bf89a28e83227424987d10f1e21cc38887409c3f351c3398613114618fc44f8b1f06b6124c3e88e5f11bd351e3608d470139261e43e82a520622a2c42b814f0715004e049801318a2057c40e88bc80a72a040318a91076a014c2478a890e0604c46c583b0891f223c449848f15090ec61288a1713c62a249048703267233a43978d6515ce16c44c38e1f0762369c27e80d924d5387e50b89e3150a22445478421184e2e141b581870d89014e54080631522014c1da883f142e278c70f8a851122) (ReplayFast.packedGroup 6 0x1eb445e8bad10064d148d2886b0f6e0fc43028a2f191a161c3108d0486b70d6c399907d03be39043d684a104060c8423f86a10d3d12863d68e4103be1b2c1ad87330d0e226c66084a11176200c37f86870c16183430287791c86219c193832100d6003c0df8f0e8943226c6608e4103be1b2c5d386a086b7216c3658e410f5a226c4bb8c8d06b6183434584a1198205ee30a86b9136622ec45f86a918221a6c0d285d102f623724bbc6cb1c821eb444d803507e21b8436e8cc1001e0c845fc886690b7077c72087ad113616041ad803519820fc442d8069064e261c433812710060bec4da8c5315ee341242dc35b006a226c66087310cfa390437d860b00d64a649be81770c264474415889486b71cc433e889b2686323489d861522620d6c43b477f846a25da34fd44d105e18343bc88668d3b35c42c1c2031199136e0eb885b0c1627520bdc04b0d7e228c0bd869f0d3a136c2e8877f0b0627ec7b249b99b1a34124daca8b0f6e2a22069c42901a6228c0c18c0881ab1ccc30980d493671f2c3de8ac69327200c58e498790ce37dc41e49779fca34124bac33f1a19237646e8ac70f9a2c4a46ec7bf0f6e4e0244ac7b70f9a28bc131482b8db22832319c63307723f42399cab50f6e2aca398caa90f6e2a9a319c3b914d1161e23c847b001d155e52787b7149913e610188d2836f13e40db801689f3538c0db8018894348bc1ecd44d04050e2e628890304321cca145ca391c7d03365ba8b84818f031c4674053942e278c0668a83051619f41ec8053111e2a2428182290c7a414432080d1064a0e2c0668a830516014c4478a8904321c0c5af438b98a24404250432580aa16cc2d584fb1e0a0c92114c5030cfa21c43978c1d042e08641088ee711d231442d985ad0c8a155c06b803c80a70334541828b0cfa2a3c02988a3084e2c7c1ec8a1713c6184c6518cb91a4e0d6c27a88f51886311a029c28b151e0f640668a830cfa285c4f186b90d822a1c01a8a910716032406b80d10c6a290c27c836d00a6228421394d106b623d411481df078e311c48a8e430e62050446f80e903c61c4c66480fd15161b2c2c3405389f20db41458631112a2a3c35c8a870716035c521863501a200d454886c107b20334541867d10fa285c4f187ad0c6623d47038915133a1cc446f81e309261ec45458e750a4603f402947318a5e3de490680fa80a71eb41b6887f10f21cc49278d7f00a51cc643f887910f64edc9618b9d073518ce3d6803515220a2c43f887d10f221ec15287c920622a3454589871cea148c415814f25261e94a3882f101fa0e6a27cc28b151e1ae4543803515221b041ec8a1713c629b46b483a5223a39147b78ae722262c421c5ca8f05161ae4543803515221b041ec8a1713c60e2c5368d6909f20e942138b111c8a3dbc88e8ae687170e2c547828b0d722a1c01a8a910d820f640668a830cfa285c4f18af311422a042138c5111ca249c37e822914b23efc6048ee70c66290a114c28b019a2a0c43f887d10f20f1411493b307291bf656d81cc845300d4548844504522da473a8a8a8c672a3c14586b9150e00d45488631019a2a0c33e887f10f2285c4f18ff5223a344436c80e91aca208c4c9438b951e0a2c35c8a870c6222540668a830cfa1eb444e838b0c320cec320836909e608241f8875087172a3c44e84f90f5a0a2c318889507b20334541867d142e278c1c58a8b0f6242bc546863306ca21d419c864109ea237a319c87f10f20ee41da8df114b22a043b7832903be35fc6fb9203249d0e2e3d68a8f05161ae45438523113a1b041ec80cd1506285c4f1838b09ea18cc27c86fd0e6223d446f833910ee07ac1b447318f5a21fc43e887910f60a943e482b7029e2a341b58ed325de0e743d280fd24860e5237ec3d9051618c450b89e3148637c49dc89b519e90e2e0668a83051619f4318838a87b30a2c1ec8a89111e40e454744f994da35a49fc43d9851618c40668a830a06036433e838ba7121902145c0cd10fa21ec50b89e3150a22444498a8f15120e2c9d382f315160f640bb842911fa228c35f8a87136626e440187a5264a0a2c92786e11a290f660668a830a6e2a14448838b15222a3c4f18a1711262a2483080cd15061c0c1d882631b1a1cd447a893714722f0c27c83d906720cec11f88df042e2fca27cca8511220e2c5488a8f142e224c5449061019a2a0c39a8fc500ae26147bd88f511da0ee41dd803d0cee15521ecca8511262a243818891151e0e2c5488877019a2a0c5e1822d13c6285c83083b104c6363453693a705e62a2c0cc8ed30e6a3f1402b89851ef6381c4a788f5126e243451c887b09f202b406d86830a9e155427b803b11be0c448c680a329a21eb41ec89e50f4913e61b38385042e08fa1ecca8306c202b406d810b1ce6011c52c832919310ec64108b7a87172a144498a8911222a3c43f838b14da36cc5468af513922a047269208871700d45438a8511262a24381822f866a3ab2114c47908f6493a066c0cd045e29643b98a8d0ee22a241f88a8707162a441148a8f0c3639721c5c0cd0ee62a341f88c97150d08be06683f1150e0ee4117836d07161db46d98a9116ea0f641d8848f8daa28821ecc0cd07720e2c3b68a8919d21c0c12892090e5e16c41f88a87045e0db46d98a9116ea255c50b89e307b22a3c008889110ea))))) (q (q (q (ReplayFast.packedGroup 6 0x1ae455a4ca38c0e14742ba49c7938e023c5854c9f8e2a3d643ef8c8b0e9a2c2c28e8513011e271c621488d869e22322acc6270ca219340718afd0ab1326666a8a7e991b24940e54c6783ae2752621c7a50f5217942cd483b9cde20ea618c3ff090a120c0074c21811e022c3754c11866a376a574c0f301de2ba2601c5cd18ad2ff65608807157d2fde4028aa8973b2b544028ad0970b038c3274b2b89fa1cba120c08f048248e258bc427206a426a01ccb2b162e2b0401a8ad7155619dc51989ff0d0e2e140748c05007222ec35488bf1f5e06a49ad9158970b36445554b2b962e2b0401a8aab0cee0f1c5338e4303be1a1c0a4814b21de03a4064847105d20ee4333840910ea0d9258bd08d155528865d08ad6941b21fc445864c93c7161c0078feb048a2c5a196c47d078e077c62984c3058a0cb469f8e78903b123c6b2881d1fc526e619b8631188238ec6fd91890f5a1f043e38a9b15321c5444989b9030e1afc1b492f7152d26e654c8a9b0e2a0cdc50d8c5111ea2414486892f137227944f1861d0a5e21da4dcca99066e0d941b483b9041226e410d49e581b6000c8d049e3866e279c1dd8f6d06c62c2410489b983d604247568a968a5f14bc2698f79021e154a4dac677208126ce29b8a9291bb14643aa47cd84064cd400745a18b4220ea3dbc6bf11e91dfe40891a88e6729d435c8a728e63221c10381748c67233c466848904051286972901b1cf2003a1adcae514e10b8e1a393e124990ae652580d715610a0e0588d78819b08d46bb40b181620334a8f93431366390441f889b02f6330401a8c8d05c60d6c7e88633237e1f3425087310e661ae430a868122762e3c31e863f10ee0ae46288057123226844b88723099e0a0c28481e9205a1edc4ab85d110491cc6250867b0942226c171817b198200d464680b10e6226cc720860d0d0a1bd410182d116ca23742abc61b0da203cc33344a185c61f349a1889b237e05ec6608035191a02c43988e41107e155c3bf88950e661a2425048958d7230c23e6c9b300da01bc03888dc8eff19bc250c89b019a547c1ad863302f6330405887311c821eb430684210dea1bfc10181c5105e12b41ecc2ff10d50d6e72080b10e621dcc44d817b198200d464680cd2a3e18346b78203225e18bc39942e3913605ec6608035191a033402f951e82f70334a8f80b10e624d0c720889b02f60fc43b98131191a3f44247805f094105ee05887311c821834066951f26861eb444d817b1fa218cc17181310942115c56d88bd0956200c6af42e382f6226c31980b10e62390430680cd2a3e4d0c3d684250126228c39986bf03061a146468625095a0bfc434880311761d84365852d0d5a4c142b5417b82f60944066951f268604c48df8c611366390441f8421184e477ca55845711ba35940288e2a82f703341da951e81630b8c44d8cc102f61514066951f268626cc33b853720be21dc7b88cb71eb60a2c9be8fbb1b1634447028ae7016224f446d858509ee137a171c17b11360334a8f9343136600d464686770a6e21dc65b8aff16e20a2c6888c350efe200c7a480b10da2234c46e90a5088a10940e48e2685171d9c17187608403115c9e1417b91360334a8f93431c8220fc33b85370c36187430f8c8d006a32dc8df8aff0ece33041718dc70762362c3e68ed504c624048ac842511da228c01e83c10515051e5fb88be81a7037c0a340cd9c821eb406680d30c1a0f643d68e4101a6183444d80d506b6011406686cb198222ec401886b10ca3f6419083f1191a05ec39986850dfe38c40ee800f00d6179c72440d3819a0d6c2ab8e410e621a0c3bf80d306520334365873106b6155c341889b0efe330445f84451176200c0698e410f5a21ac37884c5098e0e741e282011a091dfe365889b006a349464640cd9c824d0c3d680cd112a1cc43bf8b9700c2308c469477f912a226c1ad85570e62390406682ff06523f44319803b0efe097244ac89b019a00d4646835b0aae390489787330d72457236ac00f03ae1bea06ac32912ed033672080cd01a61cc4306889b268633040988fd106b6155c3d6912f0e661a0406a84a10daa22ec0bd88948dab1eb40d686d5117a2256646880307e22192310c7bf19522da47ed8fba89434d0c8df89b311ba22549168ac681ab390489780d481a7226c3199343198204c47e8835b0aae39044d987ad0a8a1a0c01d877901a60bfc19383211ce6097411984a118462192250c2b70bde182c3028f0d00d6003c394817703324e02069c35b0aae1a0c9a1889b198204c472089b30f5a219c4c3880305a222ec45e81ad01a62372066c4a103ae033431049778c1a48aa066c4451c820ca444d8cc126861eb48df88bd117e2da44019345145e469443583f10c0a323400786d508e6319c06646218942075c7208329113633041ad85572686188430686050e62011c0078683237e04c4a138ac712ee102421484c1112a0f144dc4977913639044da83f112ee32324dac3290f5a400c138827504120f144e08d0492ef226c6cd8cc090b71afc70846219c820ca444d8cc10f5a21ac437880307e22c7464644a19c820ca444d84a1098a131c1ce83c51a0a1bec100c35b0aae102419a81b5113633044d98e410c164a1c4da845d1f4e228c4e08365213a0adc0c38200894311147208329113633041ad85572686) (ReplayFast.packedGroup 6 0x1c4c783836501922d8c01a8221159e2afc4fd93a31c76228c8c485b31c1233844b288f51c7e41f47b68e7b155251ac43b81eb0a5e237a683c417066e124c3898f0706ca03245b1803504420b446838acf157e27ec9d18e3b1146462489d85b31c1233844728e0711ea38fc48789451cf62aa482c89e510ee19dc1f381eb19fa3a9401d84d909a2154a683c2d1011e105c19b87131e0e00d41108d07106611b48f786cb110221e444188a31e321ae45c38a749e33124c01a8417066e38ec3d68ceb161601fc9ea8ab70f822aca783c39d07720eec40f8f07040611fc18e84c703be293c68394b09e0f0e9401a8c07296229d483e913b16692596670907d149d1c4e249841711360f546fd8713073a0ee41d283bb14ce29ec528847d03be2594901920f0406003c27c8e758bbe1bea389c0350926105c6fd8ac113fe2d8c34fc221082e38ec45186bf0e2642ba249c0350442105c19b883f1c76228c3d685b31cea1a7c3be87bf01623c1c5b183651c1242bc02b899f1e32124c79689f3227627ba796c3370e262ac431a80d1202d124e3df85b30002124c389863515613c6671d87ad1cea1a7c3be80b11e0e3a8475c4f07873a0ee440f83290ede2e5c433882f001e12047834eb99c761df405888930c621efc20b8c85114616cc110833716c60d94704807f1f2e032485784f31db21944497866f0d0e1c4c000802913ae0edc10d47138b66088420b83370e2639ec43b4e759cea3c6420b88a31c7616cc41f8221066e0ed443b8e09162e41345b690669ceb3c6420b88a31c7616cc3d6803504420cdc4f38a9710ee1c04796871315361e9413c8e751d720f8273ac337082e38ec3d68f191e5a088445185b313ce00d454b88770e262a6c675889b0d4a1b8c10186e51e7651c468388cf161605d456e887900fd1c4e38987bf1ce93cee38087ad088a4b6c9db878515353cb64138b6d15353c6601a8f190c362a5a78cc417114638ec2d98221066e3c641da8c5906ca382415b86351f2e23d44f78e7a9e3318c420b88a31c7616cc11083b518b2382415b861b1f2d3c46260931d20a90936126882d004a075c0074ee990f226aa750d28d02e90e2641782031c3a37d4416800f07121d3a715c8d31d4201824d5c8cf119a11fc101469f806a088420b833713561a7c0588abf13f62b1c77488a516c61af435f821911ea39ec8b8469f806a22dc20b8337104e33ac2c185771d3a233ca6584f91c56220c36586e3289a0c841ce8b0b0dda1a7c1b2864d0796369415c88770d361c0c35c8ab29d3b111423f92db040609e48c888cc9c57209ca6584f920423f7a4d5c4171c5626ac1048d591d3a3ba677483bb03be293a786c71528093ba61dc83a50776207c53c8a4f08fa1a82715c721107e00d411084171126160c7f28ce1157e29e455a88a5074a185478e952316c6293c15b81df20ce38ac2d3863d0d364e1c3659300935726ac240847f001e080c750cb970c0a12d2270c4e10bd926ae750824d2996234c41689ab071237d43a7438983ae0e22750c8b7082e0cdc3718203105e5134190860d0dda1bc4263839d06ca032475087550c9e1c04753cda510ed3a8601a8417066e13cc5858ceb157e2aa430d867720093a7638a88270f4a370c4fa4e918ede0ca41e282769d0f1b2ca564e759db21e1473a4e7b8d2a3b8c0f3944299d71e9c3d18279110233ac1f04e759d4a0f9a197c417066e0ed462c904d065d392688088769a5341843e48ac899fb0adc9658a04988309e40fe8d2907c1148e03b815c8443105c19b8e4919fa03241b283bb14160ed450d83a51426013c025806f00e20134036822127020da41088209073a51bc5078c411446273c71d88a3190a1eb405887c10e4a28cc43b83290a46289c34a8ee31282457a291c52307e2037c121826e9c93026404b84171c92286c1da84ac9c93013c025806f00e20134036822127020cdc71d87c11466105c45180b10f5a51bc507887b01aa287c7248803241539268d287a507e209e451383e70e061a5443b458390f2437476991ef0b0533f6027804b00de01c4026806d04424e0419b8cfd1912289a67ecc411446189432891810cde13cc3428f868213224c0648369041204243a8871529ed08867248e3b0f5a31045118a270c4a224c73a83bb14160fc43438e3719fa08848034e759882288c7248a272092287c6f3807100de01b4027804b009a39d43808715284e2c4a724c61b1c760cdc43b87011882288c3d68e75076a392450d4e759882288c44993d509e6147c50f86771f0d39261dc83bb141e282c1be8e489cbb20344264e49943e41f4365908a99630ee41d283bb141e284c505832908fa314a620ccb1188139065b68b129963184c19b84170d7238ec3d68a2710ee3904068836904121c9451583f10ea219cc6584e41866e21dc71d806f00da012c720891d128205740f994429c830cdc43b89cf19fd281639290ac876f0edc20b833706ca03247ff8f6d140a31747c189ef13ee00bc2a989eb1c7f147c342864e89a3134479e4e2b8b6216bc45245cd87921732713c4f120e13846093800e9bb70ee45354db381d21b7a6d4ca7f1d2a2aea6cbc7091d0d35fe4048f389abf21d419c90e90c792cce44483331665356e5bf807e9a2b29847b58a869a1b037c32946218f7a1882682ca51153a0ea453d4ce1957e)) (q (ReplayFast.packedGroup 6 0x1714019850d0442105c71d88a30b660adc1f886930c621a6c4eb8a4b0d3e1afc83388f5042e15c234dc0331c760adc20b88a30b66088419b83bb1c1e3e5c7d280491d6633f48df4693806638ec15b8417114616cc110889b066e23c41dd81b51c1e27bc5588eb31f4914763028033041238ec3d68df710ca0c9c41485eb01622174349875100d614746d046938c0a148c6fb8751064e148442e806a8a4721743fc43e78d8240621b4c01b1dae193a156c141028a1a2c72141f383be00920a7c3290b0e131c78881d701aa003c0239370804b18146fb886d1c320092019c337082e0da46ac850d044238ec45185b3030e07cc390852300662394833891f121e0eec43b878507c20f9c0d280a90d360572019c337082e0da445181871c760ab41f380a91f66069401986b902ba246c9c68631088a1efc15281f30d2635641ce811b0442226c1dc8c59103e1dbc35286e7149e23c4522885716824b240a7800e8dcf11142bc8aa113ce3dc47d846a58772207c1d286a480670cdc20b83691c760ab41f380a9029a3ecc0d284450f7e148c0f988a3030e1eb434980c91ab20e741dc8c59074a0eec43b881f01b61c04484891902ba1a3c01986a594de3624a5840338066292454a85798652314a019c76f07aa224c2bc874f0e9a087c28c816520e203f40198a4f1da61b9a291c337082e0da445181871c7635641108635015a148c1568fb307ce069434a815d123a24343524523815a18d40c385b311ca243c35241f3866e105c1b488a3030e35640f98635015a148c352c3bb01b5148e20b88a31c7616cc08d8221066e2424487891911ca41841568fb3159a0f9c230869502b907ce20b8d5907760cdc43b8e3b01621df420b83691146061c2d9850d0236088429189f7159a419c1568fb307ce02a4387870d11c2238c48f890f128a07cc34dd13b01b5148e20b88a3030e38ec2d98221066e41847f688e51c0e247c487894513ca457c35c85228d270cdc20b83691ab2143411089ff1c76228c1dd85b3030e1a4c0588ac91a521df44728e0718a2243c4a289e50c6a034472446938a1a105c6ac83bb14a20e9453d8c59153a0cdc1b4811b114627fc1ea90ef15ae03241ce8693156e077c31a80d110ee1a6c555935b0e1e1c348458ed111b61b64751469b8d162d6a349c8931d6a15e64438883111605d410f8c4126b114361108417066e38ec4518dfb231216cc34986310d361afc2868d5906d22394703890f128a15e2286c69b082e046c41f8dfb2312228c71d85b304421afc70389450a1a056434a893111ca243c34986310f820cdc43b8a0504a23dac5038ddb159a3e0c1b284d909a203244f28e3f1a5a2aba34dc6930c62105c4518e3b0b664624110869b0772535234dc69b1c761f0420b88a3231237ec35246938d26046c41f8e3b0f82462420b8dfb11461a6c3898abb1ed61a96352817d288614340f38f2912811a9671d87c1082e228c2d991891bf6088419b88e51c0e33f448f8931128a21dc10d850d016a1a92389c69b1c761f0420b88a30b6646246fd8221066e40e475f8e0712322414498850d0a460d941dc821b00061a960f394dc8a4740e420b88a31c760cdc31a80d110ee05740d285228d37105c08d88a31c7616cc8c48dfb04420cdc6ac83690776061c4728e0711ea247c487894513ca18d406888770a4607cc5038cfe83e7117c23081f3226d148e96d939d0a4607ca349c417023620fc4518e3b0b6646246fd8221066e44ec35f8abb13de239470388f5121e25147b585711ab20da42bcc3bb13c915c620b88a30d7e38ec2d98221066e39ec2b8411b8442105c44d8337006a124c2978e3b114616cc2bc8b6306ca382415b88e51c0e247c487894502361a941978dfb0a1a02a434d815d22761a4c847469b80ee112c1dbd05925b50cbe560913b156d046e01a84930a5e15e420b88a31c12088471d85b316c60adc02b899f11ea18c47cb811b13fe2a7434f832f0fa1046e20b84930a5e228c01a85791c12088419b8e3b0b662d8c15b86311f2e381c4a2893111ca243c1b280c91bf61f044f2850d0d2a0edc43b86830236281461b869a8a1b105c19b83e328860b7482c43b7892614bc71d80350af22d8c15b84171146382419b85b3044223944878e07128a0d943188dfb13ca1f047cb893100ae25c434a8877140a07ac3868ea50a1a00a41db469b953238fc5494693882e00d4249852f0af23db44518e091c7616cc110833716c60adc70389451262186c33d8877140a07ac8af905f0d263f5c7c14579882e228c71d87ad11360ed47428a9d0d4a37ec3e08a9b15321c541be8a930cee26e22b8ccfd10ed15968f7873a8a5f124c01a8221082e0cdc3898f0716c60d940648d07040614bc603873b110221e4441856513fe2b0453d900d0c3621dc0f58703159215c441888d3088a3a7496d939d0f5a0aa44a98ea48ae32b0430d89ff0412003c0eb8965114a1eb415b87550ae22c2c3d4827907c20f9c98c8ea50d9a15e434d49658d721bec37c8ab70d0a3f0432a473b93564374418800e8acb0cdc8c48221082e228c71d85b31c12015c4c7836516c600d42b289f30d8a29d40688e950e1a3c6c67e4565882e46244518e09066e38ec2d9822111ca243c1b28e07128a44ec4f28f6d11ea2d8c39d8e7b10ee07ac2b2452f9a0e080c20b83370926) (q (ReplayFast.packedGroup 6 0xe843738571117e1b2c04b80990956198a2b8c099012a0e843738571146e09740908235142608b422288b90f0a286c1e3839101d2364450f87b78c1a3e8a090c3a10dce15c451b88bb0d96048450587850cc7286c83e858128422c8a090c04d009e0e843738571146e476445d8099012a09741188f4b107e273c04b867b0e260484053866316121d847dd89970e061f441b088a08dcf0e84350ca330c7320347a1457184a22d9c42c43a184a20e8451b863914360efc2b8888f10b115c631c8a1b077e15c451983a1146e094442c87e90d4222b231cc3a1146e15c45198a3b04a20ebc6f08e8310b10e862b88a331476026404a83b900020e8412e8a17142608b42438347112e0e6c3c28a1b21924e922b8ca3b0132026c31c8a37233e15c400086e7145608b411a8a17145e1c545098487068e225c426884f0736200c3d687a50f463f5414b85e31e0518e651d809901361edc50d884d0742200c31c8a128f6f226c1df806d00de01340278099012e026c7a58217109a354c1d091df0956201420587d508de258c4cf467f81ae19fc60443a1813202541d0940c8f4328dc3c2c42123bd1e06288864c8e77025404b86928dcf026404d86e68e27025404b83c302451b9e3d8884e8d4310248ef469f8162227a34dc0990136425a34ac4f31f0d1a4e07a81208ae3026404a83b904b9147633b8a1e8947425c51b43e78c4e0aa63398a2284df22f445d81ad0dae09bc5738b1d144d09be58e89f28443321c18741bd95b24f747e341a5909235f46c2417d9da621aa0a2c0011521050e2cb81430702003a08fc11f033a048a0a1c71b0e3a05c444487a10b224a1c202411b8e2a016c1f890328213042435f86bd1c0d0426451889f084a1f2c70340b5864601aa03ac685110621e45d94049976601aa019c893270a1fe2000c417066e046c024800114d6376ca378365159a032403a803318ba3c7452a8abb03be1a1c71f8e43028641746d940779c0e2674628820b1dce034443b84a31e3500ce08d80490002105c19b8ddb06ca00cc535820b1de651bc503850d044238ec45185b311ca419c4c6869f0d8a03441f34075823601240008417066e376c1b2803314d6082c779946f140e14341108aa11c76228c2d9818711ca419c4c6869f00ea1b1438892728003046c024825100ee02d4a738000816b046c286804915ae0ca403b803304420cdc05a83bb27ea29542bc8587088a07cc96d939d07e2079c1548ac502b205f205ac11b009204245668417066e0d940a28a550a1a2b5c01982090a3a011c7488a7f0ede0ca405a4145823614340248ad702122b343b784170066082419b83650a3a2abc064832900ee094411081df079636240f9826f088a2ef496d81bd03ce0aa40a2821b0cde1a1c4988abb1b4a349c70341098236012420b80330412143456b833706ca0694054832900ee088410c821102fa042452a83cb1b1207cc13784450b0e08b41bb8a7e82130cdc110811b006601242868ad700ee084420b8365034a02a410c817d04121474194810b02111476064832901aa1dcc3d691e914aa035c55d8e3f0d0a14720d2c417066e0d940648077023614340248ad7006608841f19443088a079c1548d8914aa3db406b8abb02fa069406a8e3f0d0a1eb428ecacd076f31dc13bc4f30c9d06962228d8906520824084c04704ee0f140848a7e82fb094450383f10ede1dcc5628acd155e235c8068c951605053e34290c48213295407a8209008e304413840b584e208b463a4077823614340248ad7082e0cdc451817d1c120f8c1dd94e727ea11142bc8a548093012412880b5207201da024c41700e6228c74280490d2502d620b8073114638ec3d68033066e0f54128807702fa382435f83e328860eec1da8a9703ce291454a89e707e21a1c0a7810928a901de0398e3b082e228c2d98033056e088419b88e519fa247c43b80b508c211344f3857100ee000c8c340b5882e228c01992db273a079c34a807680eb00cc71d8417114616cc15b822118a20cdc34f88771dce3e5a039c075093a105c19b88a30a3a01cc0be8e0900920f8c40f84450652314c3524077806638ec15b8417114616cc1108e07128a23d449788e5123e0cdc10d8c8522be02d40ae8077034a0eda039c0331c76105c45185b3056e0884472891f18a2147403a833703be012467e800110ee207c350844525b64e740f380b50d2a3e5c0ae80731dcd147671d8417114616cc03a80330a1a088419b89ff1ed615c428e8631207233f451a451d8a1a2b044ff83d51c76105c45185b300660adc3d68221066e2adc7cb868702fa510c0f3814f15920fc4084c1092141053e15b8c850e4a457c43b89450c3e18744714075806614341108417066e01d44ff8a511ed638ec4518571077606d470782b70f0101d603a851d082e226c1ea88a30092053c349ce090001053e1ce94b1029e207a000c337044200cc20b88a31c7616cc67e88770c220adc703894506ca18d47cb85710d2a00044f78eb922bd01260198e3b056e105c45185b30a1a088419b804880eb00cc2868221082e0cdc71d88a30b660adc03a8049a8de01241dc8e09213a419a03ac07513ae15c41f88a4a8ae300cc71d82b7082e228c2d982210ae21eda03ac0331c760adc20b88a30b66088419b83bb036a383c34d8f9711ea01d42b8451d8a3a) (ReplayFast.packedGroup 6 0xaa451d817d143e02545118ea1006619dc05c42a98236283c3b7832917960aa451b80cf045a01cc50987130c721eb43fc81dd1142102426288a5888a31123e6cc3d114118e608d8a0f0652033c0398a13234a37dc437880323ca136c57b8a1685531fa496b40958c62046c507876f019e08b40398a130e26025404b82a914360ca45e5863923a6285c94393fb1e12282a31cc11b141e18c41548a1b065228ec6f3817d1bc2287c51b867d226244ec20493fb01ae282a154c0cf045a01cc50987131aee230431c8a17088a0aa434e8a3a8f0b07dc3a7473b91221932067c0cf0dab1cec50f451d8c72286a0bec7730c1a35bc1018d9f105a1b52067c0cf0a3a05f231cc07314261c4c31c417d943601cc509871302fa28ec31cc453118105f650d86390e2605f4817469d8d3a35c441687cc8c73286c51980731426026404d869b088e114c50b8a3b109a200c31940cf8a3a026404d80cf142e18e4519884d100620347dc8a3a8c73046c5078609141619ec05c4609865218e2067c8a50a3a026404d8609019e28cc4268803101a26ac51d40cf8236283c3b980ce8c1322bc2048b830872046c5078b430f0a28cc3b98329176e18223c2c07314260cf404c809b109e3d0c3d68803101a201451d8ceb145d147628e873b143e1e1451d8de7115b285c30d88ad143600d40398a13067a21e408d8a0f16da21dc517870314561dc464f852f146d22b60398a130e264c4a3c2c0731ff11cee33b8cb68d43010c1e581df139646ec0df907c803f035400f87ef1705147628e84450d421a6c50d46a18a3a01cc23b88988c730f2c8f3451d8e26046c5078099012e147435084a30d2a18e451984ab143636ec45e424d918a0932251c6a100e6284c389811b141e026404b84ab1436128c50580430d1647d460246a1943e01cc50987130236283c04a809b0cee1a6c50d84a3141636245198f430aaa0cd470b469b8e26230228ec3a105521a6c28e42a985520e8234dc3a100e6284c34a84531436221403a9287080201cc08d8a0f0cf64c7c4e58a0a8d2b19bc0398a1300e201bc036804f009601346f386730cee186c5118a1f066a498c74493808d274a0c60b4653880215c6042806a874321e41d08de70946282c2b888ab146e2c8c30d80731426046c507807100de01b4027804b009a194c9c087030d3621dc51983710ee631e46f6465390f2220408d8a0f06fa1dc4511874d0d7234822b8c61b00e6284c19a87ad0132026c7448a2b0ae2213c519457180e201bc036804f009601343eb8e40894701cc50987130e750e860398a1308a6286c389811b141e01c4037806d009e012c026901f146e0e8420488a10f5a0cd41b1820909464e043e08729146603547c344a390f2220408d8a0f0e9e1d543b8869487cf220c43c86871d6a038c96043a180e6284c2298a1b0236283c05c83cb1dbd02e60398a130e26025404b8693141501ce389811b141e026404b807314360e848ef84ab0f0a10242058445146e285c1a3840109460f9c51d80b910f244cc35040b98236283c04a809707260e6c1e480b887cf225c1f344a3894628cc2b88639112e28ea251c06d00de0134038804b009e046c507822d00e6286c38983a123be102c50b8785146e10241d7913326e63cbc51d8a23270243cc64d8803145e128c2e6c7730c1a33b22b8c22d0c721d1c2b843e7872617341cd43a180e6286c389811b141e19ec3398a0b14460f241d0888302ea05f408b43a18ce6288c337807314361c4c04c809723be12ac3c284090816111451b8a1711222be41a383ff080200c6160803082fb1114460407382fa01cc389811b141e025404b83a114160f9c09180c901ae288c65f88930a3e1a1432943e782fa2c8a1d0c17d00e6046c5078b2306ff077c1e2868b0ee2272c0218b5b24ee03fc651806b032a0dfc00786031cfe2e6a0bec0730236283c337867b0ce619dc5058a23143e1e4465f88930ee249dc96040b981d22842039c07100de01b4027804b009a4e04039887f068e285c0008a37137a2c4c3828e970c36184c5138aef144501ce08d8a0f078a01cc337867b0ce619dc5058a23143e077c02189cb16b6038c05c83e7074101ce4568a3b00e611c450b8001146e111408d8a0f078a2df4519832902fa1fbc5db8b831c4505f608d8a0f01aa2c8a039c11b141e0f140be8073146d05f638986a10236283c04a80970af2282c09180d71832288a039c04d009e01b4037807100964e0408d8a0f0d3601cc5198a17065213042638409250e075c450860b0f5a05f40bd48ad8236393450748a5800228da389c713074a284a42ccbaf0df51c4e38983bb1415215e3b78bca8e27046c50783b51436077c3898a331e86200c4068a3b08fa480c27c4713873a0ed450d811b141e01c4037806d009e012c02683291b12446c658844508e2161c2048a3b142e07cc19b876f07e24e0451387031d2e0f8c34c88be8ae328bc6ae8a3a8947488c50f43a18236283c02189cb03be052c07183a1013201c4037806d009e012c04d804d029e28cc71b812b2702224425140b98172090c2b8806b1ba61b9e72a89988ae30c8ca5343a18a36144403580b90646090ca53412182ca1444506411b87720e8404c809504ba04843af8571141619ec7028a270e262c8c40b8a2f04a2216406b811b1445198e1a3927a8ae3)))) (q (q (ReplayFast.packedGroup 6 0x2d06a5883628f7b1efc3de8370966f09540498370875b21cc1d6867911e22c3c31c4b2f9e9219a2591c6d50c712c6661a8aa496231a6c1b84b0da4162af20d2c51d06e100de4418879006e01aa039d287098100a60148072809700a402581a48213012c08440778052012c03b4b09809633f2582c04b20cd2c0e02580291abd08a6014804b04510c96014804b06492bbe025932e912b00a4025889495d300a40258ae88c43012c310438b80960e2a40ec02900962072575c04b005231ea3bfc02900961dfa573c04b0052300251dc0290096353251bc04b0052434a27dc04b005213ea3a0c04b00521d0251ac02900962fba131c04b0052098a009c0290096004a2e7c0290096173a481c04b1205214602588509313012c01489889467012c0148f1a8b7700a402585ba8a2f012c01485168cf300a40258678945f012c0148b2e8acf012c0148566945b012c01494aa9457012c0149026944f012c0148baa944700a402590e8842b012c0148214943f012c67a42f3809600a4179401180960042294c029009614a250dc04b170d285e0258b0c87bf012c1ef4a138052012c9744a118052012c7aa4a0f809600a497d4a0b80524d72503c04b215d0abe0258029055d27fe025925a93f7012c85249f78052323a4f9c029009649ca4f7c0291d3127ae0258dc493cf012c76d49e580964d024edc04b2665275e0258029260d273e014804b14590166025802900b126fe0258cd091df012c01488ee9373012c01490e4936f00a492549658052012c648415f8052012c0af4963809600a48ac43d7809600a41eb49538052012c7524947809600a47e14945805244024a0c02900963bea48dc04b24bd246602592748d4700a402586a2921b00a47714909809600a4878490780524352480c029009626da47bc04b0052353a47ac029137d23c60148b0491cb012c7ca48e380964342470c04b1fb5237e0148ee691b7012c7bb48d780523d82460c04b00522d4a456c04b00523992452c02900963ec23eec02900963baa3d3c04b00523aca3d0c04b1f2d002601480088f0b00a447047138052236a36ac02911bd1a6e0148b088d2b00a40258ae68c7300a402589008a3b012c0148d648a1700a40258906896700a402588f680fb00a4025807c8947012c47243a18096381a02bc04b00ad0e5602588f48713012c58843718096314217bc04b1da90aa601488d684b700a40258dd0849f012c57541438bd61baa08dc68b166d033e1cb84b30725031e44b8827018d026e02580290cee14dc641409995821ae455b402f87d62ae2016c45d174100ae3438027182e22443268e25001610ea014d29913de00ac33b89eb0cde00a4016802f178627dc28f80991f0900ae067802b005e046c4f5809b1da227ba08dc02d005600bc3b388711a21026e016802f2092050a014c02d005e050c08d867313de19dc4f5876d0ee200a404d4143978627da08dc3f1019f27cc30d905e81370fc44f9861b0056026c3b88d1113d5026e4ff889307e227cc30d877b0a3e417c337867b13ae1e4404d8755110e02e638c87171a19026e0178efd19e627ea014c2090051026643e888713ee1d4c04c81750ce627ba04cc20913ee087c014c9db005a00a41dc825a812f220c43c868500ea194437f806b01c648fa04ac67314e501ce0258cc901ee447445f86a906e2418a038ca4d128e29da037c299052205ac0b0858f00d501b6045808d186206e2027c39b072a0f24285404da402227a025c0cf045a0134027806d00de01c402580991626326c04b8a330132026c51d809514361a6c22280cf0e26477c2048de300e6365412783ff110a4bc204aca3b009a013c036806f00e2012c04a9381019e08b423b90f31006233c34a83a10945026e026804f00da01bc038804b012a4e045898705019e08b40398a130e26285c19e91d310ee186c6f340998e260134027806d00de01c402580952702033c1168073142643cc4018099142e474c5d88a3b1bce111446788ad0da9026638980cf045a01cc50988a50132286c026804f00da01bc038804b012a4e04067822d21e6200c04b8a3300e637f412791f70172026c51b40b98862388204dc04d009e01b40378071009602549c08713019e08b4879880300e637f412791f70116023c04c8a1b1b2a025c5198a1301361024943842f16321f6c44387a702860cd45858a2700fe44ec511409b809a013c036806f00e2012c04a9381019e08b4879880300e637f412791f70e06365404b8a3308060ffc5ed888911160ccc1a787ad0fb61f743d5887709c620dc88c865514450266026804f00da01bc038804b012a4e0438980cf045a43cc40180731b2a025c5198a131aee477c34d8a17081211145ed87d90f41025e026804f00da01bc038804b012a4e0404c809b109e1eb43d78a2f009a013c036806f00e2012c04a93811e86200c067822d00e6366451d8d950f4a220438e82f7119d02560678073012a28cc04b80b9145e1c547a188031b2a1e9205cc0951466527c06740978f5a025451980990136213a04ac7130172286c04a87e90f41025605c8a1b012a288c449811b141e1dbc06780730e26026404b8389147634dc154438981721472154d003040637d43c2824e8173046c507876f019e01cc19482a9147602e45cb91a520064794240824f03ee0e2205cc11b141e) (ReplayFast.packedGroup 6 0x462457f91d910e60aa436a869b06ce383c48e837102b638d2420c66f108629dc38a8845104e1f5c3d2931b14e214dc3438a410076155442085ef0d9638ac9814845908629dc449803514ea19bc53d86850d0e2904860855714e200ec128853716ca3444695855501de13cc62282091a5e39cc17b884523b1210e4218ce912df1eb49e34843908629ec01a8a750cde29f43e086870d0a290453890c10076324c29b8b651a2203147ad8ae890871a1442186871481210e538883f006a29d4337855710821b343818537051614a2420c03521825302399c17520210b261a586510c9a037c07185210e320b2205cc689017100160028c828baf175c35e83888baf2ac436083888a93152445045d188a205b4253454984d62ac436186c1113a1f242a48389126a134c4e0836321360ce48d7823f0ec5152655886c30d821f241ca892f0f8209ac584821b067246f431a887689a7210c3bf819f894a067c25644d1942a1d8c1ca81e51e51133e55886c30d8221dc58488a083d32ac434080d70c820eec31f86c30d8207a466e83a319760dac26e88730e662a5c44e84cd099e1d8449d880d19c21f8c4d441e995621a0406b863f0d861b048c48395125e19040f4800709fa133426884d304360d6419a826b1bf61ccc54b8ce10fc634c456241e981ae1a0431f86c30d820eec8c4839512d624bc1c4892306e215241b28f6d03d21a6a2a4c68101ae0eec31f86c30d821904210835910ee1c9c0f585d10a1113761dd80d719ba0c5c1b583390d36109c1b843839562035c1dd867d023e18fc32084f50d86349c1c1854910e607ac26e8365084e0e241ca8923125e174610d8c0920ee46e22a4cab10d860eec43b81e906b20cec34d8a1f1141047e55880d707062af41dd887110ea185c30c86231c1e0d9c213811f1582175c27f854914661dbc5304549841213cc27f8751072a015c3d687d70daa25ec55f81e70f121e342e89176823f2ac406b83bb10ea0d9c31184271c1e186430b88710cfa35ac2eb8389072a1b540f287670ec6152408f877e8baf2ac406b867d160e19021c1c67d0a0619041c186c30451172e558860d154a182c96b855b8f5a1f643f48abf24422af2172c8fd1da621947ec855b00d6162c2f6401385ca147416885b30f7e1ae436184a3124e26443d88099113a004c4d486db040633242e384a705ae12b22e3c1c51876042c4d142e585ca1b0c3de42e59b8a2ac2135c3bf061a09ac1df830d084a108c1729001216a32f41c4889d124612b40cf81cb0b8e25fc47a85c905c20f0c2fc45c7877e0c3421282e5197a2274256819f084640041c489230396042c1b890b5160e3f3c33286670b8e044c28e82e11999109621293a085cb0efc211830d05ca01e40d4819f035a12b444e8d9113f9108e3e3896e85cb0b9421185cb0a3a33dc1b845cb9562175c2ea909088470efc35c85cb0846042c6a987c906e214742eb85d5160e3f3c33245cb95621af435f8e990846354c44e87c903020cc61c48330884721042e588a10a3a108c1b84e99861a400465e8389113a248c748c1cb09590f0e1e18f149cff292c8828a869cf721e434e4e658642215427c4e4d910a26aa724c0d51b121a32720c47709f220b400781d71c53136c37d4e25864e2752711c07d129d3886306944d040644ba70bcb85171938263b6851f0d0a183425c8e289c0f4a0c5b94df586524fea6f6cd1721b22d726f3c76f06524fc48d24ddb995229926e8c2231f15371635f87bc9b77123c5ba851c97e72fcc2b34db381ae293a185c30b21f5365605383789b0b0a5c9e94c3380d230ca6bec7a5243621aa6b8c1d501fe0522641cc830a11056e054817902b535be3268175115e065489c46e98dd229726b2c16b0801357e28286b71971357624786a90d29064612181909a9b35340e54d4f8a1626126a6c4b3124d34de2fc8d2d80ae2612694c08520e134862438dfc89c71c5c271874c9a0f24cc34a4cff831e06da67ec69b125533d606880d916210fee24083fa93ff40344ff41d981c60762676c891032a0b3403582df0b7e1704326862702ea44e437a819500d604d437347378c9e032444988870eaa1cdc57c4ceb90e60ce419d872f00123cd205cc51f2636221c05c4cd181622bca65fc87b110e19420ecc3cb03b117f64018bc68bb71f046d542c38742253a05cc893017109de210836b2136032413b872e84e703fc47340d380860f242fe806b0bb61444139824301fa034a139c273058609d22fec51b0bfa15d25adc3c916b52b9e6c580930c2619cc5d28c27145a2bcc22a8ae6996f4fac27c4c6790d618143058c67001d32c64098694994727d49084c9f91aa22045e84c918c7224dc11f4c8f8fde22c2641c05712e10d260e09212819f0d2406744eb8a3e13ac7c24c7b874226743ea4c798f5e2a6263ac1750ca9314610186fa988b1c543aa8f130ea531069418af8987b14641a7448d81de0bda09ec48d027930de28e8f5c8b4b038c0cb42ab855620343b288ba855732d461b8b7d035a1a54406893b09da228444f8189055616941c44c37901a212416a8c9a98232034600cc8710912f7e04783c50b0e2f7a5b1c34716c6003a5f7c213084e27025dec67b14992ec62d78b8697570ad45c3c1890f412d8e242935096a70e9453c49dfa1e62b321e7d1ab079e277a0c8c2990321)) (q (ReplayFast.packedGroup 6 0x1aa136c205158617bc25784f90a5e2a1c31993eb1b022afa102c83f095e08147748de111a626f437686f1115622bc16f8caa840b09b453a84af158a081425085cb086239fa2e5c5ef107e218c26281dd00d622c43f387f5157e2ff479c8abc894320fc2f78e34840b20fc2f7826d094229d425781df0796131c05a84c3063a0c8c2df85b708622a1c1028ef7157d12862578d15086238d49ca426d8bde20fc257826d14c210dc5628d1508620d1c6f08863157a38d44e184c5157e077447c806a886f225c250426d886e12bc1e280b50c0e011c13684f90b962b12136c3c5016a01a418e82451bc2453c13640b59706195c26081dd0169172e2f7883f095e01a42ff85bf0b6e218c007843103ae08142638bfd1de910de41f84af078e077c62984c30cae3ea421884370c0e16fc2db8ac5150e2a944b6831d040a38b455f44b183be2de437d44af8b962b0c2578b291582181425a8b3c895f12c42e58ac5095e2b0456184450a1a2ce454344af89622b142e58ac3095e111443587ad03a22ce645f84710d9629d437d8d4903be38f22e5c4b1158a12bc22285cb16522b044358bb7175e2172594c4b11b892c3645886fb03ba2bf2436c06711622bf46e68abe8b9712c4562844516fa2b0460c85ca90c716fc45844b588e62ce2258c4af1dd211dc240847f04062a1c00784b51bc226f455f8863158220142588603161a2a92258c47f04061bec2588b2890c73ba43028b9710da3bc445744b58a5e2b0a257c2ed095e12d443184770902080c543800f0c0a2b04594850d1585218e56284b510c63474560486385da18144318861001e487c23a8b3d158538d617f8e5d158137162228b7d158912d625a82ed1aff080c91e8ac49a6322fc5624cf799b6298264ac705157a325455f80b10d3e321467b8cae9a5314a4411900f117933de60e8baa99b3077447e4ccd8cf229820b6c16d0399327673f8a749907128c4934c458c0e3e8a139c7030262098a0e9c1d304e515e61dd8a4b074a29d41dc8a61076a2a5c0008a8708e236245608579154a14dc7168abf0fc62b148aa880d19be22f457f87690db21c3c1708c908af30ed454b83a514ea0ee453083bb149615e40008a8708e23624560868706fe0e0c55e8c398f820d7e396835f11412de63658203158a22ec45f84451b122034560457995620e741da8a97077229841d28a750776292c2bc8ac10ce6000480591891ad62a1c1c48471187222846fd8f070f822b1455e8cdf101a09bc1bf927916f130e60ef8409098515e62bc8471167b0004543491f8652446a489c0f711c5241e22886948b57203444f88470b562e1a1c1c70304d712e455e419ba3b20aa43b1876103ca238c3898f81232505761b68ab101a2203415487630262057209ec8970c922cb2054c49d07aa04f462c80a9089641ec2238449158a29d43248abf04d60c3467987470a7605760f28c908153102c1da84a7066e0d940bf813d1fee129486f8c5907c2335c0f3819b01520b4c1fb815d123a247c49784a30966086c2f98d7e827b2b041ea813c84d70f54135813d158109ae1ea849d20f62b142238a75112e102c19b83b5070609447cc826b29122b0c62c8ecd095a192461c820b02fe2afc3d68e5f0f664f1c4f98ab087070f5424e907b158a111c53a889708160cdc1da836500022b0c62c84ad0c9205fc55f8c390f661eb458493c7188e2ac209ec383027a0ea23c2c94906210ea61da8a87066e102c1b2849d158a41ec36c84a5094e335c0bf890701523e6a09eca8700022b0c36583b5093a04f42488a75157e3274385865f1d2d0e0e543800115860ed419b840b06ca316424e8be7158a12441d78abf14ea397c6bb8c9d189e0ea40f280f702fe30ec3c28926827b225c4688b3d0279085655886c30412244c15c8a4b03d219047b68ac109e608541c18abd11422a943d6876d0ea1244e0858ab10d861b044508c83056e19042eb835d01a2244c2678c47146613646228ffc99071b0c36086310c760d9419c833b11420adc2eb837112261a6c2668f17188b19a40d580fa914f1c3c36a44238d8202742d888a684d7104418683bf114609ac318903b084610943d0445ba642116c66c8679101e0eb261ec83f006a2a1c23b8565274a43744678abf0dc6080c17a8c0914ea0d1c1718a3d0659302601a8e2d154a1c2c45b83351d2a2db4558861103663e1250aca15006a2a5c599cde1158528565508de115b127f655e803515990de607c8379135306b466449a3974a14746a383708ad30d342b448458f521e947ba85e523c9206e4488f7e8e6705d432686510a3637a403540f38d0a03ca325c07d25fd03ce01a8a7501e629e43378a710d0e2904860864b107e1ccc2ab870b1036210663185370ece21dc0f7852919211cce53880f317c629e2325c0f3299d056e9b98d6881e71a1c01a8a7501e629f444893c71df21f7c6b48c8914ed03ce3428a710a6e2904337884102b64a8c53780352182295c53a8d1101d203cc7ad8b65108629dc38a8893084200045798a6d0f5a11b432587550412087c399836a8c971c54323864b0a4214646218291053234a4035446d912630f4599415b94e200d48608a4114ea059c2ab8d110d9603bc2368ee102b629f2421c70317860a2c648415b8a6e3d6c520803514ea52c40008a6d08ee39044698a7b1006) (q (ReplayFast.packedGroup 6 0x99c5618ac1042a1f0455e87b1157e1c5459e84af250e10bc45e844509422a9425e85ef0bbe16dc2de884d23c61ea4a5982ff07ea003c0eb86f9098e070c09987cf1496047c4498c74897b099c5618143158208543e08abd0f622afc38a8b3d250e1284552840911461f1c3e48579095e1bec0ef8a4b023e18c444985210f421d5410482848943050c56086070dea3e8c34284a084cf12bc13381df149622c42048431150e0cdc0da93c71561099e257814304ce373c68a4267895e050c56081d1100622c437d84310bde099c42688bd05fe4852257c7ad042a2b0c0a18ac103a2200c24e84af03ba2bf45c68abf157a270c65a8dcd21ae21243b281ad05ae388c11044af8f5a050c56081d1100618aa10ac14315820744401889f2312228421485aa828707440a187ad10a6104c5618215095e217447e87f9157e2af49a188a10e5a1cd486b8c771bae2e1a257c1d10d9612bc562882f040512be5fc81d08827214c42a87ef176e2e0c0ee84c50df60bec0e085eb001d08566158143842a2a943068fa308262b0c06a8a6103a212bc710814f225e075c0a144af94960ae45588681077207444018b0723b20fac2a586c10d8603bc51984dc8827085455280d514c218344588fa3081210c45258c19150e25e45584215842a2af43818c2303a109be47f92d684b30ca442b4215842a2afc61281d0842b07444019073104e3b4c5618ac503ae22ec36580011c522a1a0e8c4af03a22b0410a8ac304de09646f38413157e1f5c38a8001150e372c5ed87a313ea01bc200887f069e2b8c3aa44b18c1a1db44324413882612bc0e88ac104de09646f38a61042a2b0c24e8001150e11b456288d309f25134378843e88db48b438581311a962da465481ad1469104e25781d1158209bc12c87f903ba13147328ac510c2546437d4259842a2b0c55e8413154a096464a8abe84b3085456184af03a22b0455e841300022a1c137857908da2f6c2588297052218143058c67001e01ac17f832902c2298462b821704b208d453a44b190ca21ac194877888db12bc0e88ac1042a2b0c2098aa504de41843d688fd1142227c0ee84c50652298410b8dc91e562e1a209c26f03a22b0410a8ac30af212bc3068d9f14c2085c00093df150e2afc6e58413158a3d146e4906108da12c426282ff04b212f43d6909f0e5a3c1444f88730e4e2e1a25ec22d1b962f6c11a8a75068e315c03787a311021c6ca71839a8963085456181d11582367c3068579095e077c0ee81d7149623f4007802310d63f642e28389097a01ac12486950b1636347358a75110222241c9446d864210fc66c886a8827234c89f84f884df085456181d1158209bc3059287167909be204826f0f5a08545c5426f881207445608215158615e4257886510d60ca425d832114c213e456288a300022a1c37d86ff250e2284365866f0b3e09bc55e821720c241341b582850e5e18ec3d0426f917e1db45528b191b2240545e7853710e2187c0d482f70ecd085610a8de11579085610a81d1158212bc45887ad0fb22edc55f81dd0e0a13141948f2114c108560e88ac1081210c45c18a870c161fbc43583291f322982102c2051706182c3f786fb097621aa102c205042a2edc4308dea842b182c96b4205916221745db41d1907e07445618215157e08141ea901f1bc226ac55e8ac50e0a1ebc5fe872d167622ec108821916fa19d45a782dd0b9d08161378205074a0ee41dd8a7514c2292c0ef9203096109be10a8abf03a22b0c1378a611bc2270c55e426f950e0cdc10a8abf03a22b0c257826f078a0f2c53a8413158a3ba46f088cf157a4d0c4418b3b188e38b457284f315622a940d98d6f1ec5104e133826f950e0cdc10a8abf03a22b0c41f84af016a167c1378bfd097e2af42368f391176102420984150b921e9c43644bf83a22cca236cabf157a1c143d78b3b06ca1cb42798059156222446ad426f83a22b0c25780b5158a3ba427c88cf115622bc18e88830b8210241b284c700fe077c15c421583a22b0c41f84af137a21ec43c887f1dd22b1410a8a871a2a0cdc13380b500ce01a43f2925d116209e47ab84091826393c53a4267878a0f2c64e421583a22b0c4de887f10f63b845588205107e12bc21891f7080222c45868afd0d96077447984c5199238e41e283cb1c79074625781d104ce2b142868a871bfa09bc8c4821484df15e40bb84291146228481c81870f5a1f04558836b157a05d4449846d04121c545f087551d022eea133c1d1095e13e42b293eb0a5e2a1a10ac1d1040a12bc2868a871bfa172c3d687c1157a1c543d187a5052e17fc10a88a3081201bc200887f069e138c2ca8ae3001e1d540eb941704d2099c25f406f852e0a44037800f0b1647b42b842158f8e0dc447d83890af222743d0863104de36b435486cb0c2619cc0f4821514960d8c6d38b9b06721a6c07d8f79154909be34a881304dd17fe14b8291033236340078a750b1647b42b88d6c8b97228444f880d0b5722ec45e85ab180217fa2d5c6c10b5507462e581d08bff0e2447a884683a32afc3d884af158a39346fd81d108120ffc13c8d568b972afc155c7b1055512865258ab10c2607a2136c5bf13e1047e08f81e8840b09b456282051586143454385ef095e3f144068abd108e21343d687b105fe2afc38a87a30f4a16dc14892871bd6) (ReplayFast.packedGroup 6 0x206c71e826b80ce224434380e30c9e1564292414398de0cd42049283094e0d942e8859f021a05fc1984129824a02f454b845307562ac444980a9066a2a1c5168dcd15862afc38a87df16e6102494183630a422cc2092c0bd152e2ac45608125158622448998142824b02f44eb8a96812f2e440508c5f0f4100de5588037012e2b040e8912e812f02f454b8a75024a2b1413581431006201455f81d1055e122c24481290c0623340e882af091602f454b88830a5e025c5618e810b550abe34288d51bfa21e44428c9f052206c2135c68504d60e0c666426b817a2a5c3b087630a7606be50b8cd4824b2f945be403795620abc1878abd0e0600dc09293c704d62b0a092cabd158202f454b836d03a2049456187c11f8a03145628afb00022a1c7ea880321f232f4879819901463242092d3c7006f2af45608037024a1f9c16682c115863f1419f4125806e2af4560868503a204840928ac310023f146e98ac500022a1c7ea848721f21e4c0d78406824b1eb405e8a970d0a22443f28afd024a06c60ba87810e6504961db8837032a34e40a140378f5a2b0434281d1017a2a5c55f87f7092a20144488121004e1fec01b8dd30a3619343278cbd02ea298412181b103c20f240928396867f2b140008783150d0c3e55882af15820c3c3d680bd152e1a1425c8ee514c205d40548a87220e32f455f8803101a3484562430f8a3e224c34280bd152e12e4772864f14c2221c06483bf0eaa082439b8b9915850bbe3b88dd0855f07448978ab084d71c8455f869f195e32141678baa82f72af405e8a9704aa2af455f817b0d3e32145d88e50849f184c33980931345074619f82af017a2a5c1878ac518420bbc0e886cb097e2f9c6c58ca9179e2a1c3548abf068e09ac12893d9049e2af43b687d710cd093e365824f017a2a5c1878ac5179e362c354826b0a3a0cfc2bc8735166e2ac4342821704ed09ae285898f00fa253c530833f055e093c2bc80bd152e0c3c562883f08422b9c558868504d6138e451873504aa1b141888424867f093c2bc80bd152e0c3c56286cb154a19dc5f88d8b0d5240542108b190a6e2f3c438861f0ece0bdc8c68c90849f093c56180bd152e0c3c56282af0d962f9c5439373160e2c6415780bd152e0c3c56286cb17ce2a1c899887b26e630840e8860d19522afc3ec85cd1af9093e56180bd152e0c3c56282af0d9619cc5589373049d0c3e05e8a9709c629d41d5830f15860cfc8e8809f184e2bcc26ec1870b660adc3d0430f89ba2a9433b84e314ea1b2c05e8b192a360c3c52544dd89c629d419a80bd152e0eac157820305de07443068e1f14c208d46bb8c73150e1a749f58abf0e16198443b433f89c629d410182d10d96424466480f914360cfc48944bd888e12f2157c2af09ba2b1410181d10a8d16ae57a8abc8b47020c55f4571852e1c545e845479cf22b12271c20303a239e2157cac10d9629d41578aa50cee405429b903f0cd6203c51342af817a2a5c53a83ab09ba2b1456081d109c62b0c48d8a87055e220c31942af817a2a5c5608a7509c62b0c57a8abd1dca29d42718ab115862b0405e82af152d138e05e8a9709ba2b1456082ef03a21b2c0d988cf157a21e4441870309c614bc5588b0721222dc429c83df13721d1c5438ef9157d14be60b93c70d0a33b47b144e3817a19cc33d8ab10056292a26ec6cb19be2b0225fcbe5117d12f619e84111aee39f41f0822d1b6112be1a38c31094333fc20342ef8d9611146988d7f09120bba187c61100562c1a177c0bd02862a5a133c0bd01522a5a127cbe7150d074640186cb017a2a5c6ec8ac5040620bc4198ac1157e074456187b11c5a1d5a0e8cac10e1602f454b81b3157a1ebc7168cbd154a29840548a87027a29d459d8f3921e61d8427985ef0a5a0f7c665866f182e4f1c676864e836702f454b888f24fe050e0548a86817b050c56281d11bb202f20a1c0bd0d96050c56081d11006127445b88cb0406231416882f510662afc38581b3149619ec81f853b049e099c5618001042a30f455e4267982e2d145838e97150d093e24e84091bf6285455e89c3049d06ce0e880bd040620cc55f870b05de232c40181df18a6131c53a83cb19ed02f605e8ac503660e946038a74849f1ebc9328b3b127645dc2d1897b12e625444be830f1096151c2fc41b382862b0405e8ac503a2200c24e81b3157a1c0c8798bc7042a2afc3f190f914ea06648ec853b066a42041274215a4ca270c3d78b3b0f0e212457d80c5140245da0d9c1d1017a2b140a18ac11bc22b0c0008a87042a20c4419800f0332200c1c68a751baa0cd48ec91891c1a06cc552867715fe2c9429b88710cca289c50987c70ec906ce0e880bd158a37845618001150e050c5608215106220cc00781d70df206cc342868b03d2292a10ac0bd158a0e3453a81431582302455f411f80d2019c34388930dee16dc96091e302e902f60e881431582099c56182151a3a12bc25080bd03be1be437d84c509861a2c2ef83cb0c1e01a469f40bd82862b042bc87b1157e1f0455e8b3d1a3a1f1c3e48a4b017a2ac415c868103d2047c81c86170c46015c44e89710a12191205ec7151b9605d405e84bd0a32310c1a782910ca512f644987550caa08240648fd306ce0ccc20040bd82ea224c03385210caa260c7e980bd080112860e888030286)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x114698593ca889702340458b62882315fc2bd8b10876f224477c43b1876a44921d4c80b26610e0e10b8f211a6a0d8c0c28902867f1c74854433191c60cec84041ed8b62279a003c23f03da001c636432581ae03ea055c0ab1b290ae6438912c855f1c5c46e4253856e3bbc1b88c7b0e06084446f8876849f2c24268422986761b520f4c89117a507461708a3482bb03b44a0414388c62efa05ec0a70e2502a60c7801680bb19f41da8051083e3bbc06c836b10ea0ce419d86410c7e140c27a81830d3612b4495830d043500de1da8ddf0cfa140c11490510c82348c0688325137d004e0a18ac3017a2a5c0548a870026320455e401382ba02f454b83b5006e0174009867322d6050c3098ddf137e3fb4575415d806e004c2cf815d157a1f0c0d9c50518ed057605e8a9701522a1c0a18ac325063cba0a1c05d006e19cc30980bd152e004c318857922d648c40a18a7518de108c0f492dd190630ea0a1c143002601742bc80bd152e00dc9188ac51b16377412741438286004c02e8579017a2a5c01b8673246245ac309863103a200045438fd521f2066421181e906624b720a1c0bd152e168c0094077835226a202ec0bd152e0ed402e8ac3006e02f454b8013088a19cc30981d102862b144698e1d036622ac4688803157a1eb444b88490e061e2c53a83050ec61d84228807682870ae4157805d158600dc05e8a97002619cc3098be508aa115c83d8c8125062af42cf8ddf02ba4134187814304a60fac58f8b03141d0c3ea3180d90e52145a0aec037017a2a5c0098ddf0ce6184c318878b213e14740ae863885730abc02e8ac3006e02f454b8013088a19cc309863103a222c415c87ad158a2f9422a845720f6320455e878b0a3a18e46ef909f02bb084410b815d02f50abe05e8a97002600dc157809d093e102402e8ac3088a19cc30981d111621eb415c8ac508aa115c83d8c81157a140c282878b186e213a157c40900ba2b0c22281d1055e2b1415cce1d115d0abe204805d158622c43d680bd152e127c01b80130ce645a4309845508ae41ec6408abd0f16213c28e916d04a60e2a02ec0bd152e108402e88a280ef28441ef405d802600dc05e8a970c621522009c0370c6202f454b8ac100ee29d402e8579055e2b1444b869d018e2a1c55f84110c2619cc4508b8f0572129c22580130e162dc215ccac100ba02f454b807714ea00dc0498631055e2b1444b869d150e2e3c0638abf0af2104433988a10f7e175c491861303a2171c4d88cc90342004a157c05d0af202f401b8ae7152d099e46f825590ee049619d8a2307f2190202ecac300ba0492129c63b060226fa0a1c63d0e5e08644df412580ee29d456083af158a02f401b8a97024a115422b907b0d2e2af43098673223a3fb431c851d122a050c085817b01a203ec36a85390cd105ee33983eb060219042d784fd06e21b5419d8eee828700dc3398631017a2a5c52582b9198a432c18085af09fa0dc45748b20824b02f4560807714ea0ebc5628a9718c2049405e8a97158201dc53a83af158a362c45e88bf075244cc34b8abd017a2a5c01b8ac10ce645ac401863116d237b44568bc3157e29842e69278824b02f4560807714ea0ebc5628bad152e362c01b867322d6184c45f88bd07521a5c55e8fed192237b445640979cf644ca03bc335017a2a5c1d58ac1006e02a45438077158644cc43c869d158a114c04b8aa50ab6437c0a188b0812f02f454b80a9150e44cc43c869d158a114c1b681d10c1a31bc71e868b0de901de05e8a9708420cd41d580370c62309c45086c30d82027c6788635056e01dc267403783a202f454b805d006e2b1404b8ac3084202a4543838d14ea270419a8c27114213741b240979562017401b8ac503a202f454b8891278e305c20480a9150e525c1c68693086a29d42df83350dea1bec03f86871106436a02ec0bd076a2a5a01bc097101a22ec45e8097101a049401b8aa5205a02f454b8455107e09443bd8ab100ba2af444990b5197a23d43d68aff23b21c0443888730e261d3c68880a71a81049604b80bd152e2df422b80bd152e377401b8aa5024a04a640691550a6e2bfc3b4870f1921025e5608ab100ba2af444980bd152e04a40548a8722662b0c01b8aa5012e19dc6c5894708aa3dc429b816b8a3a44444b14097817a2a5c5608ab100ba2af4094889301522a1c8998ac3084200dc5528683184e228404b85b308aa115c0b58a1f0f421b1428e8a31056e262c5dc836b12d60464709416b884201440e480231c1e404c19c894b125a086a094cac1006e2a94558805d157a224c05e8a9701522a1c8998ac3184e2bcc4a385b308aa115c09487a10d8a084c5188307131e39cc49481ca825310842128187237a0dac7df88730676094c2dd876680bb017405e8a970af200dc55282550e061cd41d88a391f8a04a420488a3012e1e8422b81870d2a147449f8949199e138a094c05d1f8a2b042bc8037154a28e438183b10e6a02f454b825504ce2a1c390817b024a29d41a38ab10842228c45080970f421eb4222845702ee10946e5840107fe1a5428e82ff052201bc49f894900d6138c30582510b861de428a886902d63b4a02ec267150e2b0c5588037154a2244899805d1581049605e8a9708a604941d58129157a373455f8ab115ea2b0c1b680370152377c6378a870286) (ReplayFast.packedGroup 6 0x4f604b813c83b31a240ec409f873e027a176c34718610906045824085cb1a243c842e38d0a374a15dc68513310abe3438f0e853b189c71b429588e60c62149c893055d09d615b8a048497144c758412b8c922b7202dcadd1d0a0eec5228a9d006a1a2c021839d0256016c3248aa080b70594122805b049614441c8933f152904ae56e8e8507762914122868b00860e740c594e704960e441c980e9110221e44418ed1152a12e488189af1ec604ac07185110092523c07e424b888a0bb413a83f11742004a0c5c8972579016e1228a9d208a283454a8ed10ec2337c07487030d9e0e4454c805b002504e66798a9a806b2a6c6798add1d0a2a6c385824505a20db41ce8139154200d4009914b0c36412a09cc53b0e1632a45b486d90cba3a5c51a41078d5a004a081c6b1002503363b989670a91016e02d92a6818f14e48ec828b104902360818827006a004c06381b7011a120c0668a811532062c53740cd904e040c06381b70496023424184f902722a3c53e84470756041c066860d1c3e29a209cc8270206031c04684830efa04e40638827011a120c2498a6c827313e41688035002622dc41f83ab097a2a2430d87030272183470f8a59046a336c7d68bc30baa209408489a4849706dc04b8490837f1c1c3848a12811b040c06381b7088a02346f78491020e092c01a80130c3611140df424b8c1a1a2c37f86f503b6080c47e849a83c31dcc81241bb8ee6010c34590c6820f00d40098add020e06ec30d8138837721cc3818aa70cee06865b289fe827304e41ad8a82827319dc29b8b2e820f04e40858a7714de35d48608adf14da29c438184a70a6e3ab40838d11178606841a286cd230a27ea0c5c33d191104e6952861b28d604e453b8a6f1aea29b45208a710e06129c29b81071d5a34440d081131786365c36683451086324c17b4139a8d604e49738a890d9a0cf44ff41398e0621dc661833d06e604be6888a82820f30d41ad408d836e209c0638103011a1b8c67786051ace233443c88850dea1bec083812f03c21a3491f80670caa494c81484e0825f209c37188cd110a22040db80c71ace33bc0ed812f027239b447e8e6b00de16548384107811a1a2c08381e10da648fc0c590710b2a14f42f641b7904e26ac0db8481119201840dd86050dea217417241bf9ad23a24a2c41bb837e06dc0308605104e26ac46481030ef206ec43241bf836e01843028827135623241948b970377217447e41b78206160c4de88271356220c4408e4d018e532c24184f90d96408437186e506423f7c26281b70f561e8c73582950f5a27140c781bb09e61aaa0ddc8b70caa36940dd83d10f6e1504278907101d2508433341bb879605f408385411c4d06de41384f9299640847ef83210dc61b2c08185831356220c0638035116e2c2c0db88fd0fb61e644e2859b185e195400d824b1b4a0f2c0be8132836f0c8436588b7289a219c9f1860d0ef219341e58da5026751ac0b34103904e00d438a87d702061e8c0998dc30b0606dca6585e3161628220dbc827026626ac3eb88c91c5504ce38a88270fae1e8c08180352606181458581332526080c00788cd091621e468d4133904e1f5c08193030c0a1c543d180350c1613bc2cd84b1018e233c24188d310f21b2c3768133097e1dbc45b8da5284230d476141338fae1c543a789c71fdd040e3eb8f0c815302a4045808f090e0d1c01a855b249a0bd425740a984060e3204cc487068e225c081839b0152378c3c182f10492040c1a38487112e0e6c0548de30f060bc470d829d00d2019415d8133036e138c13c822d03761e5474587510ad2200c04c851f26c106de1a38487112e0e6c124879516aa221c38b83cf001e20b47ea85dd10d104ce44b869d112602a43c18347090e225c081839b1bc60bc414e84e31c3609e40dd83fd1d1606fc2b440a9868e121c44b8103073602a40fe82f107ea4d42054c1b702660d1c2438407112e040c1cd8ae10ffa3a2c95880a905c506de0998347090e101c0c78409112e040c1cd822d037606dc5a68e8b088615a4401829305de4d82149c03511460cbc6fd8ce0836f04cc1a38487080e225c081839b01522b8492640a9890e0d1c01a808d011e02a41244133912e1a72081c487068e00d408184a107fd040e1a38035090e040c09982f50ab504ce9a8829d00ca06da081c487068e00d40998293020504ce99180a88207080c7ea8347006a121c244914b020603fc0968133053e003a081c8970d3a080c7ea86c7020506fe4018099806a02646709178813300d400991fd0d7202643d890f68377156c2438347037616ac0df842b26a106fe01a81b700ca063c6c38782837706ec2438347112e00d405481fd037e0e6a054c3ff0152101a0dfc347006a121c244914b03760bd40078103026604b414f41bb811a06ec0df8e011fa906ee2438347112e0e6c2d58fd5248e06ec7ce45ab912e0d1c243839b045a2b444018b928b47328c3a8404f81fe013a2bdc34f1ac901be3d2806f0f4515e60d4825a8ad3080c46a455b912e4252241ccb70d3904ee14b848302751566417800e8a93183434582030de9151e2ab88408a2f2a8428ad045117913ae34484ea803b00745554505806a004a271c1f927311376683828089a32b3c56484cf8c3605ca25fcae30c9912260fe84a11bc508ae38e822b0ad1)) (q (ReplayFast.packedGroup 6 0xe7424b8add123e3a0a24dc42b020d125ea1a94b115ba164453d870306e616549fa81df174e1b2c37d907d0c0a3d9c25a934a84df2e0c21c8431176e182c24b849b1d1a09ba2cad4b115ba077c0a3820300c2181437d45918b22033441f87748b231024a1a859127d2110456e84310b2735a43818877019a307c56e8f671dc238b45a94591a86a1c0c0668c1f15ba3a0c19485911706308c6fc45919d062b7419494b114fa0dcc0ef8025096a052a0a4c14916ee1be2220cdaf14f9033606694b08297000453640cd9d06010c56e839d03be1a2c2c9814b0b22181c05a80cd09860c8c0ca92870881164ea588e8315ba0e74021868b180a077c5bb8b9a8b231a2c1ce8e8300862b740ef862d180916360b480128b13101c77245838772207a010c89700411436567850d151513ae3b8804309d515d619a83370ad729f40548a8e87273d7c56b432b8a721a6a17cc76f063e219a175c17109410b16306886b10ca0b143b9832a825b183424d82eb12ee21ac17c812c85d7183424d831f05d604b63069157115621e41cd839307a604b47c6455b910633bc858413f8df61bd4963813f219d1526354881c8a8318142f2885d28550bd619082f510d514f630284810df513c63b7832903ae2f2c4ea44e989d23fc2201cf33094109c6193832100d6080c60740479bea1dbc1948dc3008e261c17c827087ff186c6df42fb8112041a11cc76f10de261c43382fb05ea100c1ff8169111221fc60a839e800f1c2c64d8dd5026208e400344ef8e3235ca26ec2dd09b9138e44987170a321d32061c1f7043e0f4c06144e18aee041a1f4c47107fe198c72c84c11bc651ca1f2c10728da004a1cbceff1ac653bc250435b8d122eca1abc90d07290cfe20483e486672a7463c8a9a862b4a7410342db802a2ada061c0cf01860e5a15dc8770c361412125c70b230a4c42122c70b10322dea05cce0905ca1fe405c41fb8d721854680418b8e9a1d543b889f4828f3a0c23f831d0199034e07c83ac819b0e746bd94b080b70eec6f8800114a500d642485ad1099002656e8e8507762914004803507720e9402d8a930ee6010c1b7868b0c1a431c29e8e55019a2a840a380d301ca3ff454a41478b8a29141b785e10bd218343b9818b01ca2a54309814683171a2c069d12101a5051e36c8a450d1600d47dd8669153603a405788e70e02076c735405b95ba0ee41dd80091d0a291401a805a82571a1c203833e80b719dc41f805b154204ac4388131051605ac09cc6d9028d04ae33b8c351a2234ec0d591b502d502be3b3828b1922000c4fd405b8a0a225c046861b0d3a43b201ac52d06de26ca004c009152614dc1ce8add074a3a141dc83bb00122a4c02d82d1153a04e401a908b1a221b2c0d5879f02522a8202dca9d1c5a19dc54d80352116344402d800f015e1b5c5b2874a815f06ac52280af15fe1da4387822d19224b8c17088bd1541016e07481ab0b8a016c474803d0aa613cc0578aff178e1da43878a99045a32441c882d505c2212445e87ad1542225c418914b072e21fc5b040af9006203421b8aa080b703a447d851d01f6204419d80af0ed208b416d82e107220fa445e8a81090e2a8201ac8710c361d84282880d154100261dd8a451d0a2b741ce800900b61a2c0218d71001e062c2798245006a147c0728a951da207ec3204035806a2a6410185fd0255091643888750c36231c282851f006b00d4550418b8c0615b42ba85e90a7a178472a87710256184430d810682572a64381803515423f54825403595322f2454e400995ba0eec522868b073a3a140218d71153a14b418a818b00120aec199824b0ada3ac4301800f048a00d409589af1542440c448864d06b6193c443948f25590cce30d865d19be1d2a125c0090a3e2a6427987030e5e0d5443b40099d0a0eec522852d0a721a2c0218a9d01ca2a5430980090e061d643878a990ee23ac42b984f30bde18f43208847277616cc67a4009953a231c56e8e850776291429680e5152a184c29c868b073a010c6b8854506760cdc19c835506ae0024540863f0c8225c427985af0a1215b44e48cb30c0e180c5e68a9b2506003c14b82ec83172b7474283bb148a2a74345839d008635c429683150a72006c1258a990e06062c0728a950c2649944638fed06760d5457586d50e5e32cc167839509e62a6c35d871b0112110c278418b8036144472381750c06003c122818b15421cec88143158d160ccc0b2824b15321c0c09088c6837f21c40df422184420c5225fc33910a10ff61fe93c6897b225c59642e988e20ba21f8c5e307e10cfe448879680df0cfc03744b98d1e1baa00bc68f002d00663478018895f1a3c2cd40138d66004a250c6af002505c60b8801289271d2400944918b26004a0b1c163002505a60b4801282df05bc00944898b1a004a241c6e10025120636e801288f3165c00944738b12004a221c599002510ae2c880128113022400944078c4a004a0dfc873037d0ff66768c1687eb1a243504071977a01c2174c3c705d10fc63458f908593224416440d38d12034a1e7c3c513c50a0e390828287570ed46ef431b86363fd2024c68500910e7e3b78b5486e70ed4352435b82ea3432036cb6b00d9046e08d856a869b20344da40bf868e02fa197c88f232d0c6644992c085e311e490b42ef912206c20c8c34d0321) (ReplayFast.packedGroup 6 0x17fe033868711221044203864d205214fe08386cb07e5019e448853f0d0a019c2f2c60d1d8e1bfc0c988ae8afb4a0c1a785ed21862be2033c0670efa14fc34280cd112215f456b8aed0866194432784f30c5915f62be80670a7e1a1433a8891086619440ba86cf261510ce7e985e5032a10cc89c82ee8bcb206c69c806505dd15f6033853f0d0a2244203864d1ec614447e98013094211e43658483001e15f46c98aec8afb19841a7923a80cf14fc34285e50cce3b9428f834b02ea193c89c8fd300ce15f42088b010d4d179644884070c9a3d8c7e986428a7f14fc9b98d45289e22fc3658ba11122101c2f1453f8cd61794066946b0d122dcc204853f154229545578ad714fe513c7b680f5066a09f41bd8f790bfe46343894689a8d6179460b853f15422b3452a8ad714fe2bb4a2783ab0aae09f407a844f25061474590859f06e119d66a28ba08a7f1b3c29f466b8bca104495c46678822198e5668ad3099e29fa2f2c4070cc617945b987150fbe19845768d9303fe1b2c40184a10f4a063c15f843a8bcb101c4488c170cc22bb46c986cb0942041c7e985e48ccb101c0ca818f0c861952331cc170cc215f66a28aed096e37342be4661880e22449418b430016408c009465789ba2d3a2beca4f14f22b4c07a95291a9114ce1a283dd169215fc2be8b2285ff14cc25284a705fe071443586fb0bd642fc25c465395ae11345464645a6924ae42269476838f071c299cba11541071e25281c7094d07265d08a54838f071c0e4427da52e2abc29986cd1c05021e5648a8d159e021c53d427b867a0f841f1895f04fe09ec13e815702a2254c51b83710e2214744048786872f224420383970ca1190e0098eff09410a36146894300da005a31fc59127590e5e448840707ca0e5c326463595a62b3453f8087152116462c88a9b01222a722c8c6cf17422f9ca28809115191396a1d8b1c892312442c843ed87da193a25bcd051519104636783f287db139476b43c994862fa452a43c383be1a1c85943a785fe0f0c1168663074e12dc601439b8e0a0f2208bc39b022e2a821cdcacd0c620e6c1798ad887372b34382861107360f2674b8a90873721f45e94117959a1c1430888770efa21f431e811714d6394c790411782020cd453f833b159a1c1443e81170412394c396411782ea090c56690d70e0a101c3be81e31116220c43e8887040e09e431a83ed022e0e6c1e480e914aa19ec590841122660e4c3c7463d9982276231ac705080e1df40ba81e315f21eb43c4878d082205dc5db83928c5b1a14569821f159a17bc7258af88bdf05d430884090bde0324327851b250618ae0808e888bdf0d941b58ccf02020cd41048a6b032229fa10fcad310fa26f4a7387df043e2abc342851f0e6d087e5698b7308121f7c43e89bd29ce2a840ba888b1106184433b85370a9e154c33286690bde1b2c074862b094e12b4222830d14d6087c2778795250a3512315c1c502264c2437b4627835a27420e4c1c9139d18961d78ad28c4702ac06d45ff889e241a2fec61520a117b63fd85e9912201ac32881951165179681486548bc722ac45782cd020e12845a1873e8bc311e408345df82d2175473681708baf4c7429e84b48bab110c38d87a284df09bc6c4429f853e319a2e7c04303be1a2c0a445cd8c2a403432145cb91623e8c3038b828b8f11e425a45bd852e20cc3d245bb9baa16ec38686d48b7737543b18761047a16ea2dbcdad117623d445e45ad8e2a077c2cc84b50b5610b47f545ab83be166c215928701ba01aa2cdd4b323c6003c0448483020d166623c91e30b29165e40a8cb0819b0e940664497892e1e8a2acc7a3287e125e215806a88ff101c44984e309de0baa191d11d1b1a1a52153c6b90a79065e0ef8323054e1fea06ec1691a72065c04480dd082f110c009437382c61282191c323059a4fea0a3c87d14060222066cadd1d060e74a588417019a29ec194876f028e29fc1fd814b0fd21fac82a847f03e6003a0a5c329234a37dc2ac4147828e29f47418417019a29ec56e832929620e7488d82590295051e45b8e83019a29ec56e832929620e741b981df04de446a066d4b115ba077c20b839d019a29fc0a38de114fa080c0008a6d08ee131c27c82ff0df6200c5ea40cd96fa105c56e8de114fa1114a588add073a077c066800114da125c26145958112164e23c85918902041a24bca7d107e105ca588e8315ba102494388a10f5a4ec438a8497166a44ec282842b19c64fd224bd28711261a1c18c852102ea087c3aa414ba50e052a18cc42d085e0c62066c1ad29622b740ef8a7d088a12741ce8001231229b40668a7f08d214144ad885b09860e242cf9286819b29f48c48001035a3a0c1288add093a0334643822108ce24444a440cd917229f400081ad15ba033460f849d109a17d451a82e1019a536c60f4417a9622b741ce849703be105c22284c2882f52c456e81df0b224fa420b93f5092e3a0c2c993fb05fe22c43d6884f0bde21622c9c41727ea22fc20b93f50db216449f4841727ea033460f943514fa4184741825115ba127445e8815175a14744a486950f82088442785f7071210a445044419c46088220bcadd082e29f42c893e9092e50d4a58839d03be130c23b8592882f16449f48497286a52c456e839d1136077c26184770882105c5364591a962))) (q (q (ReplayFast.packedGroup 6 0x24455b411d81120baa076c2091eb1032e06580ed023905966928aa8827f0ce41144137a1be0c4209ac15724d104ae2249088822f0cdc15d400d951a003456740e3958e50a45b640e1883e240a061c52d1085023e226919c80933fb4198403182d21002015c2111219009e38d858f0f45008621580130033177c0b78ed2801722440058019075e305c09e8027115610dc3248d8300d61fec0ca8193004238fc0ba801b1116221c6c18897221a1a1c32380c30ea639bc94483148043224432a85190e7205940104019803200ac02480e1006101260958687225e183437f81db03aa2edc25c88b1011e17ac1624031803200ac343803102ea4f6c4e9836880570064024802b01c31fa49e340678d9e5182024c8910d0a1792015c019219a00c4203817503c61844a359373009200ac5d280e10d9e442478b86a915d100c600c9373219a00c4279902900ce03845668101222a2b4a070c01926e6433436788bf28aa51444b78e50819f42647564067a6e6224400988af278e063c3f8843a8063006444889d30ca9006600580190d0a04840188887110605d4033851f0c9e2c5406782e51c2e273403592850c0e07dc887940707e22f62067c0190d0a019c28f864f133600c40ba8883001604841e98fd32272033c0ca81fd16e6101420386110b2204045b68ad280cf019c018404987922912018c00b003200c444886850c9a14447b180c9024206e407080e301be012408b881b15fa1c7414789ad108a081a08bc0190d0a3d8c005803101920b240dc40e182b63d8c7e984a10d960c22018c8910d0a1934288851b1ec63b94090928315f203841db80e301be15f42f68031051a0b2c16386030902041c37b84e9026e04d42b98dc10eed0386448864d0a22146c2198fd30af901fe367845102e9006600c8ecb00fd022e094865280ff01fc95c8645207901fe64080198032019e308840700ce056c3158acc80cf0edc033401980321a1c44888d90c9a038c279902900fe0f9431f8afd1036360c21d82bf04d501fe44880190d0e525c326403191222be401882ec803351ac0708019080e056c55094e715ae2abc5668a5502022a441d8827d0aae31742058c5907663ab44a2872511ae0dc434a85f7060a213a00cc0e10032002c4488117182e10246c1807f0caa494c265808b10062c7455094e715ae2abc5668a5502022a441b183b10766084462e86d50d36240c85183948117006c8e39029238a27e47ab92430536023c045860f097204fa03fc0e1182e360c0ca89830a4a01fa0dccaa129ce33ea0adc6cf061101fe070889102b62a84a73810100fe2a420adc0e10032045ca358ba12992381203fc40b00fd045e4488c17178206540c786552052004a088c485038503861db80198032224483740199122019c00c88aa80db0ed40044067880e05d401586cf08a100ae08b8ad28033125400583471122006420486612506525c2cf85bf0caa3f4c89c844b247e1bec25c808f0b8a4d4422281c900560f04004402b9442071c0e44019868e006403485c10caa3f4c89c820e80330d1c03582c1080a0bb40368fd324a60064248400b9122305c455800b176e064c0a788911156305c0058d6116ce019c44888ab0d0e0fb40154067801643349b98b67112222ac60b8d6102b6019c308917080cf2cfc3d68d088017019c44888ab004e305c28280e10d0a0bbc29783fd0c9e32fc00d88830a3e146c005811100d61fec25781930df21b9487c8ba881c3224403388ab0f5a305c0708afd0fbe2c6c3f28195032635a48868687167e1c0c63b84f316fe1952070c067112222ac0dc8687043e2e343f980e0843f00ac0ba888b0d0e224445580270a0a1fec83784950b7e0b7c37a81d50dc6080c00b8def168d06e6033889111561eb460b84090a0a03340dc8b8d0fe632040c98d6900c612dc886836501e610f44af837701560f8c13d8ed9231a055c51d88090be6211a0dcc067182e102444888ab004e03343fd906f092a17042df8ec701e60cd44e0807f0412221c441888b02ea18cc86d8e6f18a1019e0338687043e06e430686ff03b62edc9e341b9843e019c34380cd112206e456b8a7f066a0d6c56686430efa10442f7862d103613cc5c2435b8d0e0d6a0dcc21f00ce03341cb81b9076e35a46a285ff0823236406480e31fe6206a1cbc687019a0d6e772851f05ca2e3439b41b980ce1a1c0dc82c98b220e5a0dcc667043e019c343889111b20d6c32680e3250617b428888b305820d3c06f81b9051a023c6b1853e843f087c9b98d451ad2019c09590cd019a0b245508a91081618d43f493db06ca032446c42c9974204aa135d029238e1ea210fc0670d0e033444884110efa09ac5b98409059235a42f48ad706ca0324328864f09e6087a2f4c0670d0e104413582c91a8a17a42ffcba1080d17a65b98d830fbe1c5414e868711b217a406f828f0f4a200c0ff42c98fbe2dcc06682c92506148439b426b8822019c08580cd0c6217fc5508a7f066a09ac6a28a9118de102c627836502fe30ec485862284d71a1c448826b10362bf42048365019219443278cbf02ea40a48cd45ff8822019c3438891076e35146c986cb1742101c81581068823019c34385ff2572199c1648411072d199e20884068593224432682c90a421cf462045ff80ce1a1c44885ff0c872b4c9d681171701) (ReplayFast.packedGroup 6 0x1c4c6d38b1f0b66094a130c1ef047d08560f2817b00162acc4dd8de5042a1d82070c51d0706324405180e12319085645d8ddd0093197402441e5901a05ee0058ab715924e4c036817b13761c0c3b08c61009105ee564867318c63fb46c588230e060cc428e84b30c723a5443b8ed1122e05ec19d83248393120400740fba83237fa00ac015003a002c07d8ad3159a36941cd40fb8392151410a81e515360ccc07d41e583ca2ad4545945100da102c45f86cf0453230468f41e5842a15140f24215959e4e4c68141e58f5e03ea0e4ca991e4e31a207dc80711762cec42385c90b5217e44be94310b2225cc61f40c58672324202ec21d0391005600e800b002a01745698ad70f5e2b3202ec89b0016007400a806d05b60ccc2a2805d018a19cc5638f270f6a1ecc4dd911d1bba4e0434a851d22d23bbc06c892d12fa0dac19c85f9216a086a062c6130ce61ebc3e287c3061e44746ee8d8b162501763098673159e2b243dd87b91fda2bac1878371137e1b3c2a4401587aa15149a1801515422b4c55d8ad7159a36947af94e70ce64eb4879872d0f16079410c80c500b90056a1d934301f6212400a8a99158e0ea44dd8dcd0ec21d8c0368331093e463200ad43b163a4d0c00a8215153503eea1d9343159e2adc5648f71188e2d7445d833904321b6427684dd16d102f67f690d703910176754803789fa19cc19d813f144618e403b916a802b017400a86730c26212442389bb060a45b401b4015802a2ad202ed41900da0172045c9bf11ed01761d58613102a204c10e8d8b0b2e18e428e817b01b2034427d40378f1630da018c6cb16dd00a65fa8a72804f21dc8b38b5e803b00a4005802715762b5c557867d154200746d289e12a2614dc0d58671006200dc20d94630a9e154c053810f0bea2dcc4e7840900ba23a4490803d03960efc256405d91f6147422780fa806f00c4222800b004e2aec5578ad7003a00a4a8980e90e2a1f7c44784f309ea3b3c3a6877b04d209841c88d4514fe28bc10f4031804e002c55d8ad7155e007401485370ce2544c4f081ab1b4a1c543ef867d154200c4279941f0836518c2a785530f46029c08785f510062dcc4e78aff23b2102438784a90daa3232018c02700162aec56b8aaf003a00a429b86712a2627840d5867d15423b3c10494e700ba31645b98a910812087c252827d139d00a60138ad70062002c0408acd15762abc33e8aa11b4a106ca3180770052357ca7383ab21960e2c068827d094625144e7892716be072c1b084ac8063002c0408acd15762abc33e8aa11b4a106ca3180291abe539c1d590cb071603442518945124e2d7c1b084a7033a072a014c89b006d009e00e8031152600a404580271a8a2a042308a9d1aa20db4005832f15261dec1288128804f00740188a930052087c58e800b152a087c30a83d501162a74549867d102a20ac013408b8e2a1f7c005828f117900a60058a95153a226c54c851500522a04230808b1aa2140c33e861322aa32e458e898928c6147449f86c91206428a045c461153a002c54a88b90b2e19f43099015198e3d3c6cb80bc80532a6428a802924160db41ea8a9d00162a54409881500ee28d2014c515241629bc232800b152a22e430980288063007415e822908a6115422684570062002c16f832f1506022c128877a85bf002ca108455089a115c10f8b1d004f087c3ef84450efa200c40985971bfa24f45b992830b3e009c0528a2a857b08a401882bd00390b060b4806a857b114c22a8457101a0af4005942105822a9c309870316e24764165c639027e311a160d4210efa226c160915500fa267473481290a6e21cc65e867105933b343ea42c18a06184c16042c78c52003a160d15528c614744818a0a857b002c551920b15650a6e241800e851f200c3d287a3283e3b3c15e81f9117e1b2c5d0828d8e2a1f7c2ea81f70112124c2504229845222f213dcd37109909ae2fc89cf109d08a6406803083ef2bf424b40bb845210ac221928300d604740b48d38806300740058031151a02ec3ef87151a3e200c3d1941f1a323b3a05dc3b500160074018865303ed00c6005801d04d6111422b856308aa0d1c47c80bb00622c7410f4031868e2aac55b8ac90a062adc33e889b272634ec04e8b1d28c612cc4c686c90b3e4a0c018806a81772adc45c80ba84d7002c00e826b1442087a135c3b503ed08a65a882fa843f1c543ef888f0b3222cc2cd842b250507de3be889b15562adc56485030cfa45ac04e870315922aac5af8bdd059e43644f3401d803a07dc56994512079083e46b887683ef07dc95c419d8da2067466441f78016007410388071e8237fc9a4880703ed081e54e8653207a2b5a00ac01515661c1439682190422072200ecc81003907f68ec813e83b71a540688712838f2a746c58a7b143a0cd40a1897501ee397c59141b989ea15fc7f4401d87aa002c44d942100da51740fe81db0372185400e88730e0a357c367911d153635741d88eef071100760e38877003a2d7c1ae8f4e83b701b40ed870515362aa45678ab500ba00da0fed45d15322b1c5538ac915663c9c0fbcfe71b1644746ee805d26be06920edd421038e0ccc00e82db16be140c15b94370c2616cc18789be838f1cb410c8211038e07245548c1d1569072665a8dcd100e1d940d68656838f2f7455b41b9956a)) (q (ReplayFast.packedGroup 6 0x123c458840905fe11544718e0482ff371c58e417ba1ae0dc20adc6150d76458a096cdb71639040e08186cf1951040e36785b8811f1eb45db872d0e5605dc4804055a842366c551401ba686002c096801b152a3124540401b825a005402a94610d96023c43e808927b622bc00d8bb7031e064c081853d0b39023e2f184a1011e014a096c015003a002c899834710f221f4089803711624a0c076812d02b62a6c54c8a93102e31920adc409068e056a096c779186503b61a3811311624a0c305913310fa00dc0768481025a003a0adc60b02f601b4305815a82f71dcc4bb80ed10ca0c7c240883c82b7056c22287450942041c239946482b722fc8a984a6822744cc43e8037176e22a40b4923b03921282014c7d9117a200c01440fb900612c46f940559b06323a00ec015003a1f64823801d019a002c02a8d451ad203ec5508abb159a369453f90df0e0619cc1bc896902fd03ee00a8d691a8a22fc3658ba10fb232b49ed88b10806014a02ac00b00aa2aec566906b14fd02ee899887d0fb200843ce4055802a00743ec91330ffe21f4005805511624a0c01080bb13260b1205dc06708a60cd46448a9880cf29c40d38a7280ab005400e913310f622fc45e86cb100650fc5d080ba803b005400e80cd0d2e002c0e38015003a1a5c6a2800b22fe22fc0ff806727fd00760058055002a0074306934301f6044ca308d690d9621dc30880ec822703ec00a801d0c1a44cc43e80ed0d96149a07dc6cf0a4d03b637a86fb14321282060cab50e0a2aca01bc16f0906128200ec00b268636a400580cd003a149c060917f117a00dc033c26500ce102c46040c1a68654a445c8aff134d015655d8acd14fe4954569403780160054066801d117a22fc40186cb174244cc43e84a102d22edc014c8b108124a0c252860b07b1007654a8a9b153249545374017802e4d9a00ac06d002a00742a2800b01822a8455d8ad70ce603b4548802901f62d940898a6b061a015401b817b197a42d401a827b1a2e17e42248d4e82271dc47ac820918a90156408867316ca0c3401b817b0a3a24844be815b00aa103413584ad056e072c12f83bd02261d7c768415b86e2056c1348d5281f71f7c5488673111e226c459840902023bbc1b182091eb23b3c3b884f314d632e477989bf04d245b46a94029818203b4548800b157619cc6d28ad7154200a41b6801d0a8a2b4c1c9870b0e8e2db45b891d926be0d0c1a280fb0e260c14186919281db002c0608abb0ce6369456b8aa100520054390801d0a8a226c0e180ed0efa0a8c5b2880323b207bc535830d197a42d401a85f912fe26044ac813f059107be38a87df111e1dc46ce8e0681db2aec6d281c30ce62b5c2a28ad307262db48ec874716ca4d7c07680fa838719cc56b8545043e2b4c1c9870b23b21d1c5b8935f01f603b45b6415ba2da34da07dc673006a213413d85f922d625f403b82e10a3903b60f7836d060a0c34130893506761c4a060c0fb02b603ec00a80c10fbe1df4447801d0016226c4598409038607e44068253150225b46ac877101d907e60058a951f922a120e1ca9d156e2a34329818b845222fa07dc0150182007410f89930545030600580c101f6062c7928a9b153a2a04309911d01223734452893d0e162db48ec83dd18d9062e06085910182002c07d82070c2644746c58ddd0d2a24cc49e943b207a347ca28870b16da47643b1935f18da07bc14040c199020052014c0cd002a0074014821501822a8453f818b0ee24fca0c5ca9122f63d62060c2150732351400a8029003a07fc6c988030d962e8438a87df0f4a1e8c44788b3085611e415f806b051a062c0c9818f28e207e425081c31eb2220c060855f0ac2448210ac01500521df4390801d0a8a002c44d821f042a2a8455d8ad714fe19cc19a8eef06f244a45b2851d12fa265c1518803141609a43ea85f927750a8e38a87df111e1e940c5941516e50a3e19a86731d2a40343878ba30da908560148015043e325c2b18a208053002c0148a951cae2a6a0e3cad31b4a29fc8ea8a908053002c0148ad315762b5c6d28a7f0ce63d7c3858cf30ec62dc48d18dd507be071c20c918311c5071e53f8f81142100a6005943b0052071c4dd83f30c26476436b8b7d1bba54a40e8c639027e2db2014d43b0051071e56793931ee2071a0dfc1ad03a106762558a25094d05fe54886731542351453f916b067a06fc6234037881e12b40bf818307d5005600a94e7002a002c5668ad7154200740ce89df157619cc93287031b4a2dc42a28037060a461420f827a833b20443818abb0ce6369463183ab006f2aec3398da5188e3fb401b83f9083505ee03b819d095500560bd8015001608541478a95153a2a640728a810c26365c6a8882b0e062f1c4718345118d0a3e147945511790a3e3be82a3001609f46ff42159f2641140bd801500163e843be8d8b06121b3c36b880d0c262a346cb88230e061a5443b893d068a238c10a871284f700d413d41b38d2a14741c48903036509f64dd8b1d1bba455434a893d0c721c0c3098fed10ee0cc409f821589fa137c39585a70b0905ee1ea800b02f62a5454c80e5208a1c0c879813103cb184c45e882b1d2a07420bdc0150efa226c0bd81e5042a01b412942698b6216cc65c42538ce647644dd8613223a377434a8639027e21dc777870f1416) (q (ReplayFast.packedGroup 6 0x26f444d8e9712d2014c21888b10f5a2bf4395872d02ee086404541979bca29cc7d08e9719b62a143488a5e829b2b2453d939327f902460559343012236945668ad319322b5c0048e9713862a4453583c5017d02460558091032e4d0c0d08ab302fe2b1c3098e97029a2a220d0d43b0342184458e81e08343002474b80bd1516366423889e9068e02fc116901f078e312a0cbcac92726071a0a9c1970b9502469a180ab02a607bc0d0809103d507be5598e9514ed07ae0d081eb066a45c20e3c1c7159d05360048bd308620d1c43e814c83d718440f0c1e10c262ad20f0ccb528621b2c27040bd8f5e02f20e3c0090e0a3aa44aa8337078a2a3453381518862085c76e88b0812305445648091158d05460a88ab703e22b3a0b1c009137a21f40b141c38f5a1ca40dcceab1161054630d92971b5a0cd46c6887702a21a520dace451a162bdc75d859701ee197c107414d829a22c20d0ca791ece4d943828e970179058e241849b09424b5c0b18afc82a3235c07b9108829b32d46e686cb088a041c31b916e827b1b3c1a840ab80123784016c02d00160024770889117a612749a180ab027a1a1409084e51d3e2b341c987af0e561e242798279194e1d1c3268209045a1cc209ed3431d5e51da055c00b00123b844488bd315922b3c54687051d5d00b601680879bc20022016c00b001222445e98ee11ad2021c09e802d1ad202ac09eca89222a2a2a016cad3005a29e2055c635100e3bdc0d1400b801222445e98ee1080e22ac6f08c17059a45bc5c183e5164d002609e80090c92053400480ab116e002c0318da5066e19cc5b68ab4827b04f43a18009034202aa0a6cc81027902ae004813d111e141400580ab152a18546408a81066e2db47648a9a821b0ce419b887316ca0cc431c864b0ece24dc75e82608157002405588970c92043400485050c2a04f46408063066e3cbc204806d036a21dc0ad836306ca04d40f580d1029a111422488d10d96238c7fe410d801204f4640864900c60cdc45b800b156a36945b640ab815600242828615027a3cbc2048c811ad201b444781b510ee056c1b1836503d603443858ec9001201b409e8f2f081214146408d6900c64a840a640ab827a002479784090a0a32046b4806d001629cc5428365088e1d0c1f083e31f9602ac6278ab504fe0544086814c82af09a463d841d1c2905361f1815707c2129c25281cb05a62484482869b1db20532015c15b005505e60ad81791fda09520bdd00d114e21da0bcc8731abe0ec47f6870719ea0ae41b3413d801205e4324813d00c60cdc9a188b700163a9a0bcc009116e002c0bc81b902f636943398de51d2e2a120dcc1790012068645b800b1b4a064e339810082f300240368505116e002c0bc817b1ad2369443b870314ee0a840d0418b9bca21da0bdcef910f24c3c319820321f2122c70e4179a686002428288b7001636940bc8097269505e69a18101024b056c43b9429066a0cec9b288ee82032ad48718a728177102c0c540ad99522da463081ad188e0ce41988fba805700ac86b8705043a237c43b833b144619041ae935280b32464672402b98fa05ea00dc75b0b19005610c8cf48013002c0048abb0ce6006c0048015024a2b34a73800b15762a843ec877d107e226c02c8a9102023c741d8802b04d2279a02cc00b002a006c00494e7024a2b3455d8aa10fb21df441f889b07aa02ec30a8d5f02b61c0c01589e707620c0410c8b5f0e5e22c455784f309fa18ec941860d027e170c48e85770e4500ae381872d0e5623bc02c833b25b1002600a801b001219cc01540299656159a004c015003600ac092800900522a6474d8a808053005400d80090efa00a42478c6116ea1a5449980ad089a053619b840b214e3162056c053195900a63ec8cad27b621ec029844d17ce347c36588031f6e02b2004c02b024a1f643be883f113644cc05d87ff0c2a00a454c80090e063fb443b8d5f02b60cec45888ef08124a0c4f382b3056e182c5af872f06d62a4c27e80d7058a1a6c52289e510521a2c0f08a5a805301b405d87d9005222c4941859f18c2123c5ba8695127a0f543be8e05163a28ac3ac8003066102b625088b1029a0cfa015c1250efa002c54a806d15663794056800b024a00ac33787d922661ffc4589283086a182c76386ff03aa3b4c1629420824b1f64823402b801601b454a877d1566379401580ad950a113419b840b18b22f9c74b8ded19ae0f841b28211015a1a640bc83f68057002c559806d152a37943ec877d07aa02ec2478b7518c200a434a8639127a22c42049283024a21dc0158362824b167c19d8a2a803700545b3801a81db04045b6401d848a1c2c30a85370372278493386d105ed006e00d800b157619cc005801b15762b4c566801d15221c14a73810110ee087406ccc7d21ae3c7446f8370803b006c5668ad30e0a002c55d94e718fa435c00e861516da056c10e8124803b0054a738acd00162aec550801d113603b4557808116be08441eb89bf1dde03645eb418f842e18543828ea906720cec86b872f02b6288a00dc01516ce006a096d0431161040e40b86cf10ee365c461845f08c214ca00dc01b2686002c0818a9b15322a5430a80e51c0a14e443b90d718fa056c09f8394820701b400d800b002a04b430a81030c1a4d0c43b8339067605fc0478673002a) (ReplayFast.packedGroup 6 0xd8c1b2820b137e33d43ee8f3e812f00244588413176e077429e8587098a0814190829a8123007c2c1406783d2044c0298067156a087478e82171de635646d3840914463d32033c1e90226014c00f870500ce339c19b88b4810300240408fce80cf1c140f4811300a60cdc9cb4055803e0154048806714d6297c04b8615213245c2048c05515662b3430a8097075e5112033c05500ce0cd404883351c5e36940c540678156019c3128a788157002455d8fe514e5019e339818e80ab007c02a806714c629940f88a5e80cf01540338ab30c2a0db4071408f896a003c0eb84c280cf01541b680cd0012127444d808f0216019c1ea8217066a186c0b983ef156a04546af815b1b4e0d8c4a2801106e20ac479589e480cf01541b68d6900ce02460a98ab4811f133c0558ab480cf0db46b4911480ab007c004805514c6299452f870516b2033c19d808f1b9d0156004805500ce2acc3db8aa70cfa1b3c6694067801201540338431226621e443f809114e602540c78a7881230f1c1f440678012015400f8067156a2a2c2c182170f6e2aa4281812d0f5a396a033c055003e160c004806701031edca1040678e0a085c0c7872f0e5a2a1419b81c280ab007c004805514c6299452b8a5f0e0a185443b909908e227a400f8a3f008a04943744055803e160c0408055158e2ad45458a4f042e0cdc66e4055810201545248a4d1cee290a02ac081003e160c004849d00aa2acc544833701ae1a0430a8c2d0d761adc76c86411de60d9c46d8a33124628a400280eb039a19fa02ac01f0b0620fc02a8fcf0a8a27b43828217031e1cbc3968a850f720cdc62e8ed91fba0e5202ac01f0b06135c4f687050012127410b818f00ce1cbc5518c5d0a020152040c01f008a00240408ac7156a29e452786150d0211c44f48125012102060408a49149a3f3c0c74081810229dc5398681031d020600f8045001211c44f480811566185407681258c1a1a0406b80090862373c2098bb70c8208140ee816109e610fc262800f10be179c2b740ed801227a4238913310fa21e443d8431154e373c2098bb70a5608140ee8161087e13140078e67074d020638281510011019e4f687050012127444d818f042e1cbc551872d1a5e39cc28084f705aa0c4c008813f129901561d0803b129e41b200fc0091bc203b4005805500ce186c00f81330cc5007e004801f183206dc0cb808080cf002c00480550a0a27f408181131832369403340ed801601541d7812502c6186c0058ad303c203b20b1c009183207aa099c0972889019e1cd8ad280ab002c00488b700aa007c0cb80670226186c3678132822744cc43f80090862044c458406780ce002c02a800903d230640668d6902c6014a0cbc1970011058e45b934310ee3d9c3098ebb08ba36dc731406780aa00240058c190fb2007c4de810300ce373c30d80cd1ad2014c0c591d3047a1b3c50d4103801226f443d87d911623cdc0b184391da607da02ac1b5038e002c004801f03d6015430d934303c2069c5548a8302062a9a0f5c00906520f14045801f03d221e443f82f1001e18142408da083d3303400441e180120f14218847117fd071e092800a836b00240d0cc190015065e0ef826f1be9054e30a917081032aec04085fd14a9049600489bd10fe21e43ec8329078a0bc40458ed3172a003a045c1d708f6131a031c4b50989002e0048de1001622dc0458153268612f403183371d4e002c0a98009011612f40318337024a4d0c2c181a082a7002400587e30117002c28281b502a6002c0da9343116e065c0458da519aa02520a9c4d114f50496004800b024a11f444b8f0b1f52437451e914318a64b7a092c00b0a0a04945648a7b066a1c0c0a98125019a29ec19a8ac90e0600240d0c89103424f1a0a9cb59156d04960058197036a054c045c00b036a4d0c0048505116e3694092808b1ad2062a0dac009137a21e477490dd21f1068660b8409170617046ad41978016002477081e91ad24d0c15d413d800a27ba05fd39329c102de074822d25e502d61dd8a488157414c527405d8aae28d2016c7af21ae017200dc5e1094205bc007400b80123784005801b005a4eba005c0091bc202ac00d800900163b8405f80091dc219bc7e781df016a5082005c0ab001602dc05fc01b00123f3c1e380bf027902de0a9801a801750ec58e800a816b00241e286f90dfe181c2ee8587016902ae00d8009016e26f47708673015504f633992448117022c55940b7803619bc004813d28423f3c0ef80b71cc21be205bc0090862077c4588c451f461fec30184b5016d054e33780092842054c7e7413d801222440058bd30279006e0048de1003505de31c86950daa0e2435b8b1e829b4ff453d40ab956e37945398fa119b63bb452f869100a502466d98f4f1551022e55a8691269d006e0558009012226f443c887f00363694566814d011618aa0a6c7031931006e0048091137a21fc43c80ab0036022c0bb8053192e058c0a6896d05e2003a0bbc009137a21e443f801b01162b249c987031d2e2a320a6c009137a21f42c9408b801210c423889e9017e45346e583c7078a0a5c1248c4a803700244de887f10fa0534045880d192e006ca57408b8012053406689bd10fe21f404588751ece186c0da9389003710c44588afd02d2006a045c009029a065c3818c970012))))) (q (q (q (ReplayFast.packedGroup 6 0xac016806d007a0024282861515aa2a7c9328042805b0024036802d00b22bd48818aa080b3418454e8ad70e6a1c0c0988964805b0024036906915aa2b6402c8d1f005a09f2021cc6b02f100f603680c28057002400f803d0a0a00ac5658ac90086033432481248087002456585050d72185444f88a301621f1c3e484290c920e541478a76805700f42828615003e00ac066858307761924054847d268602ac0ef9203040613e473a88388057007c01e802b0a0a1ae467c87031a1e033a015c703001200ac3248e9514f900ae004802b15a100f6004849d003e010c04b8acb154e2b24566867d1f26337c81c8001231235ac45e83950742128c1c481ad11da258449386fd025a119c47288f5270216ec2aa8535007a0e94065412d917a02ce17094da812f025c021c009003e12742a28043025a2b2c5648acd000240e48c48d6b1f262df41c488bb035a256c03d832308cd01ee03d8c8704f5010e004801f019a160c1dd90ff0d16077c0e989cb00862d6c07480c90c2619cc05986410a5a13cc2b686030c0e003c1e7806b032a2f7a096c49d01860166004906915aa2b6487988bd1f8e22ec3819265147206b42e981b300b23c7451a4125a77a473208ac69100a9019e1fd814a804f3eec64d8b6905c2238a00fc02715663794033801f2842002441f8ab9010e2a8a06cc8771fda0cec02b8371130a1a6c2fd84f70a62153a043ca390262418429b80230c3a187c5e188750272098c28e896305ee382c47483bb0079019e0138de500ce2acc043801f9576023400f408780122ae4043873520c2036443a8e0b06e2044e33d84bf13ed0366098808710ee0cd419d800914e62ae47f68001150a0bcc55a8a3920c21cd47e780b501b2309c44f88a3152a1eb4204801918ad03663d08b87030e1edc6678a951b16238c42140b59fda28e4830873500021b3c42d8ba106e2098c351869b09aa4832043c0091572151439a9061010e21d470580298c3a187c01440878012008c55c406781b202d2014c05706e225c434d8507071d008e51c813120c221dc7f6882b066a0cec47182630cd2210c4fd82170772008a013c02700521414046815300c750a419b80a91511009e01480630a0a023401386150d7230b40438c27016235e454981df22e2019c19a8329079630a453840878506291a013c0092686141430a8aad18fe19f401340638052018c28286b9010d02ae74b8a42810f023434f4063801200a4043808d15a218349a185050c2a31ac0318e1f10ee3a5c1018335151e0e3453e402b80121414635802a810f00245e6817d0b0500a60148acd0156021a081c16911fa0062047c6c109fe350a043c00915962a9c33e937d0c2614dc7b8882b0efa349c7ad80eb01da021c54c806d162e2592043c0091596184c7b885371eb603ac52681a700022a240ef80871b1237d42eb9286810f0024565867d0c263dc429b8f5b01d629340ef882b01da349c0008a89207220fc2c18a63162e026c582808714ee227c45082d1078e0a9c204808e81db0a2c07140eb8cfa184c69395130a6e40e41dd905101de13d434d8ae906e22c5c14540ab80522b3400485451596184c339903901561c3438780eb149a03646a38b1700ae33d44b885090c8103ae81c8613077641446a38b17027902ae0048613159619cc41580011ee202ac0718c61104607943b140e38c2621dc19d83391d2a0cc44fd8ed0815700243398613159621dc19d83391d2a20ac0008a8920723dc406b90511a8e44c44f784cb099a3c5c8ec828b0ece1b2c9a29381045a324408e82a504a208aa014c029012f508404b87030156184c7f6409780124b4c5568c7f0e06009a014c09701b2030c01440d980da160c2c0836f0c120d246c440cf843a02aa061c21d0e0619cc05540298012025c01487b7179900a6004870325a631ac56c8097043a21dc098882b066a00a412880c306dd00a6004870314d2509401440978a8a025a060c70306bd025e0048fcf012e2b6452a83bb0181025e7e78097207241843098f711056098a060c21d0e0602ae83090391ea2099c1b8409780123f3c52992d30776035c381887707d60ce419d94910262328427e8567027e1c4c492863911d63184020904f0245024606a83291b3e1eb447e88031da6073c3e640879056268a040c6131a8e4474415838912ca1a540a18a6e80cf02c4a1694411cb5018e0048acb14d250940c78f211d521ee43dd833915d61cbc4df863b0312333a02ac0011509007e0048ab901622acc0608f2114be3eac71d8421150a1a4454a4015885e018a005c009153233445654009810e00240d0800b003e0154040809100ce298c52f90990206185400489bd0102014c3ec88b125ae10242cf821d1d2e35641b287070029019e02a8091012e2acc00481b7159a26f4040805302061f6445892d700ce10242cf866f0c2a0cdc74b815b1ab23bcc1b283950416034436a84d91c09025e02a8009137a02040298337042e1f640dc408180121f646e740678fb2002445892d70c1642cc37a81d7204212ec1c3800e80ab007c02a81e90226014c0338a6314ca207c04b8a5e80cf01540408505003e019c4fe8abb15a6160c79180ab18b5025e382821d01b23a5a033c055012202040338ac7156602ac04b8d4b14ed02ae0f4811300a6002444d84091706167c19b8ef31e3a) (ReplayFast.packedGroup 6 0x1df4003801315322b2c566883f003e18c4010405181be32fa010cc2715e616cc0008a2d1ee2362c63086950a3a24f449f895912421f440288a31056e1b140e583170cf628aa009c007159a004c0bf8009000e2b2c00080130c362b3436788bb1042208c5d090b7154e0244531802114ee50a46c683ad10ed008624e836d0f6e28d45de882a8027001c00f800915962b340008a890022371c2f8937c8023101c08180110b8e004a008c01102064a1c2008417069d006643b8b71018e04fa008c7db0041001e00880070032141430d80870c92002438193bd0e5a21dc1ac93a2810f176c0a64023801215d200cc007011a004405885050e062d746da8eac8023001c3818009022d001e00f863100220944003801901562b5c043802325e902ae38190610f8233e46d589c911420b3c108818906ae2e1a011c6310092101c0114029869e51f2011c00900024efc1798fc5159e1c0c01484291c1a382c45188a125f221d404b87ad004608243378c710cee06440ef849911ce03f4221871b0922166a014cfc50e6a1c0c830827306e20e54014811310ee483429c813e803300240038011003e18c400c870306ea02ac55080010c7a2bcc6138a910f9602d420381030f4200dc2508e0d1da6120453f813b001d02d657987cb0e060dd4128885b02120e5449c87030c363fb443b8335027e14e45e1828b047d02ae41f82510c620124203808700020bcc5408a9b006e040c25080130d96120422188bf001e0d3c6c2408794721cd43818375010e2b6c22b80a105860672043c703026228e40a94019800e004400f8329010e02d4065840700322abc0008a91241600dc08188030155032e05a80870022001c00f80011522028c52a87030652094430d867b10ee3fb45b88557066a29fc42183c50a6e022c5578ed31b3d02d60438011065220fc003801f012201242038001016a057a024c703009103164358c670c160a5c9438bda816b00dc0818ed3015712840099219090210ac70840a39bea0f0c9434087800e02c49a1801f0c62227c5ae82cf11420ad45c3804905e62b4a024c1310169001e004870315b20044128801f147204c40038049153e021c56a906916fa366445d81ad08a60314070408780122a7c3be883f01461c0c0988a391b16021a051c703067208441c283b106c62d74397818503d9021e3818331178606bc4214049801209443818ad91472001c0438ad520d22f245be88bb035a0122043c0090efa1c0c0988a3904a220fc00c8bc526c62ab47e386770272142c31c816b133e24dc0438c9104c20844051872f0b6249bc3e940879b1e22e46aa40198d0a367c7188ed2800f002456c93dd15a206f445d88bd035a239449e81310c7224dc58e80070661004608c8011003e18c4830801914d61c0c10b8dc91392021c5508421184e09dc1b180970cde1a1443a87a1155e2d9406c408794d6085c4e48ad719d21eb40008a910efa18c424e8087080e04f401b87790059021e10b8f9f13921c0c4ab8dc920c2186c42d887706e20e241ca80ab027e2684475894b09ee2094836803f0cf62d9200cc01120c2046400f863100323f1451c873514ce085c04392f5184e017c0654087803e004408c80191f8a299c00482170e6a1c0c0988fc500024efc8308631016a101c0438009042e3e7c27987031e421eb4318864d0c9e21ec0648d3517120dac05592f90812200c0378c568033007c0a787350e0604c451c883f20c218c40b082170032021e337828500531c0c0438029004505868308a5b1b16054e61382630a3a1e1421240198002085c6748f9f04ee1eb42798a81016a101c01b80190c9a12843ff81c8805b3b4c43288670c0a00b20a7c83f00021c0c098814f14b202d409e815314b9053e3818131042e3e7c2798ce90f5a20fc00080b5080e053c3bc815f006e006476984a110ce1204016415f8e062a0c0a9c677010d053e2038685027a014c32640b58e06186c43b833b0169017e6dd805f06e104f62038037225e053c2409021001d017602e8ba08233004400f863101624d0c79082f314c902ae3818aff23b233aa008c0090e062b64a128a69003e52347cf8a390262054c0088ad51ed641a45e38b7d1b32336c45d84cd035a159c0708a34802300243be8a69284a3e7c2d88703026228e4318883f00222a7c6c5850b133e1f4c20e830714620c04055811904bd00460048a69284a3e7c2d8877d107e04f424e8011001221d4381813114d23e7c0af9363155a48345f9415f801213cc31885450d0a1edc675804514a6132c2668f530cf638142a18e55080e178209ec13d1de6279a0a9c0090e062b6451c93dd037a22ec45e902d035a0cc20a8c00910ee3a5c19a856a822f141408b8a8f015208bc53e413d882a3e6209bc5b7109904ce3e38d32824b1b3c8ba411580022a3206dc6771525033e0048a9f151e514c19b840b1a3e2f9c8b9820105b21d044a481368197025c3d040c38af6003a055c05104260c1c766836b095a0cec0e5890b01b5025e0c3818906d5016624183728087077400a403d878e077c3438fbd0a7a35c4007402d8642003a015c61502f5007e004801f00562acc55c8ab715ea1f0454a8de51e42045452f402b8012007c015802d15964ed40368009159600f489d89fc807b2b240048a991596228c3608947231245540af402d803e)) (q (ReplayFast.packedGroup 6 0x2bcc6138c61040216cc582911d162e038a040d03901ca296c5378bef010103fe314800f0906075407f811081df1db430687d70b324adc007848301da006e08180ef145a11149b38089003503be52290cb09e63fbc43e801a81db18340dd402f800e014c0618015002200bc0e480e79c860f5424e80cf215611b4554809b0c2614dca89911d03723d6c07480df01d6293a06fc47103be0f1c9798fbd0282039c261402f8022014c1ea849d000e030c00a80cf0e4215143db8fcf01be02c40be80290276032c06b870b005e21dc0848fbf067647642d789ee81bf001c02980c3002a1edc02280111f9e1db4306854507aa12740678721037e037c7df846d149e184c6a390cb09e6152c2b780ef0a5a27bc84891d90d96148c07d40df819e376c9bc908314ca1b6436b88bd037a19043858a3516ae0b743c740cf94be11b455a40c38e2a1f5c0818599096a030c9b38ed3011200da05dc70b026206ca029c053014305140384053802220fc05d8053032a033a029d421000e014c055806302fa002c0c886711e3a07244f08d3b0db2002c68980df0d2a00a4779838880a7001ca10883f038e000402a87150fae4e2418d8a8300a6028469d8d110db206f429b876f01d229b47ad81cd078e03ac0ef82ad01da032443983671e62190205dc01102e2065405a80ab0016038405d4195800253445408a851a8e06547b881af91421b0c4b282b705663a4c65d819f18c235320b8c00702e205f400581b521ea032a0b8c007000212749c48a850ce606f453681b504ca06bc45e8259065203541e2844502e106d63b6860d005a075c24186fa835f000452c846d1515037e3eb876f06524694016880303ae22f42228117078a131a050c7d70e2a45147f740118022001c05c863101be01c45508aaf0842228c0008af3152216cc0d78ad30cee092c12287bf0f42382c70680a110ea189c32540df8022001c05c80df035e06d40e4c06302762f8c06541b5835e02e40da83d50c621c8441f90ab039e08cc11881c90e16205c2368fbb13760cc20e7cc9b0393008454d41af880e00dc44981af0e2a1f5c76988990baa22320dac407006e224c0da81c90ff205a433284a10d961204293800f068e48ea0e4c76f080e00dc23f86cb090222ec007880305f106d60d781b481bf004400380b90c621c8441f80cf038e1df406f40cf816a018c00580e1019e06446898d8b22e619dc7b88c5904ae258a06fc00100422a0202cc893006607ac01ec76f09dd00460038011017220fc06f807100c6002c0c886771f76032c02c80291c8638cc77980c7007a02c401d890918ba34ac2aa86d70b5234b42fd4011802200540e740df800e07240e780b900022a4406f81c6839f02e47218407112600dc0e7800f0642010c25a87f903d222648d581eb07a2131c2608319250e1bcc37785210b86122408e41eb912632920f4c1cf080e00dc0078321008600f4238834711261fe40f0860b0a420bd49b6865483c34a1c035828905d9073e20386050902217408387f908e6150206fc0b9080e224c41f80110fae164c0e6868720fa0a7432884831e3e037a0e6d46b00022a0c52c8a431ee214dc09c803b1a51072600380b900b200540e38144802b0ca412c928704721fe40ee853d0029071e000820c80b31dbc12c840711261c540168059073d00b63eb802c83871ef46998370827b061409e41bf81ae36cc2368a3e80ab015405541bd905640e40a18e95162e268a061c10326ce1e943d185590baa0a5c23c842f018506de3eb8715117606dc45f4085810a06d644c81b4837329e42368a56836f4c2c2228803287e01bc11282931ce20d3c2178400836b1dbc3eb81b509c60d3a0dac76f11261f5c5f084ef02e902163b788930e2a1f5c7f784ef09c614841cf80851ad906ce5b48ca9037e326a028c71b00a106be20380370206164c16341a783be0f0c943806b055e4c7c2d241a188e2077c1e183c72821002600481f480b7002402d419d80122f320cbc009277d02660048098832b00249bf419180124d8a017c009005d063e0049068831700245ce418980124e0a0c2c009046d05fe0048af082fb0024969417980123c020b9c009296d05c6004905482c700247e3416180122fb20afc0092905054e0048600829f0024635414d80124e7a09ec009239d04ee00493dc823300249a641178012516a089c00927ed0426004949081c30024a2940d98012506a065c00915a1031e0048a7c816b002454f40b18012294a055c0091571021e0048ad480e3002456c406380122ab2026c009159500a60048a688017002454740078012001c565800b1592462401485050266216c1ca84a30712249c0268a99276a2bcc269861b23b204fc43b836302f62c241d9830d033e3a42026c0090052001c5658001151202a400480290a0a001c565800b1592186c8c4813310b60e5400f8a77285221dc806817b11e228bc07b8a63154e0d041fa8070805300240038acb00162b240008a892312007c3188acd1f260aac45d8ac70d9600a454c804d1bba2bcc3e3805f080e02443d0801b0942110c212809702e21e6c104871d048100a60048ac9159a3e4c56588bb0d960aac5638b7d088a00045448c97080e004e048801b088610ac14b80288017001c005808d2686018c15d400b800e004c043800a8123101c08340878012) (q (ReplayFast.packedGroup 6 0x23455a8a7900fa0cd42c086cb04060b4450d402f80220064004808d0a0a001c3b780770076019c017403b865236240f9806080230064004808d0a0a001c41f80b9008e01f40088033a8d61c2c30d8b7116da059c19a86d1148229c452b8537007500460038019001200446b486871d4200cc1e18271172e077c4498061098a10246dc407d94f22aa404d8a64808f001c05c801900120234282804700a6019c03bc2590ede11dc34e84f1250e052c1268de680cf35a4760405394f22aa41ff8a4e808f0ca43b78ea10066019a022c08d0175010e19a8ec0805f2a2c55a8db31b7900b6065861b0e16054200ccfe50011005633b8a82802302e405180771c860112004c011000e1c8441f80150012038c00c802d184e1ae40178aba80331c8441f804315422abc210861b0a6e19dc45188a10d7a1afc5b28c350da2011c31c869500fa14741c489a50f7a2c5c00c40478842092c1458b171609010e01886310e4220fc0174031a16e2a4a004c0150022001c05c800900e227745504009817200c405a80ab0d9e2e847b880091176115422b85390eb20b2a018c83f017200b4390862f005a00be58e8817004100b60728895152900560178011000e20fc016861b002a06642788a6b00622abc72185370cee026c53f8b651a2203a401d8a550342037a018c61b00e218343b680b915761ae4339809d185a13cc52a811b0062160200ac61b00e2010c557867716ca344461a80e90da2011c55d86b907d63dcc06481df002a0ab453583c7013629fa023caaf0a6e20fc03b804714aa29ac01dc529007608cc81b8768808701c405c8abb0d723dcc03880b915761ae43b6860d0b02005425c85e7132a046a016c02f002220fc01680c30086014ca1090b7112a2a8a029c00709e2390c24e83d5008a51ac04284f103ae1c543eb81b700a63132022c1d703420f0c71281a680870044016802f0102030ca108007008a20fc07387150fae3b4c021806f0f46162c6b6889514e62a8c04d8a5e81030044016802f000e011c003807728d612741ea8081010b42ac23686cf02c9020638a87d71da606dc02187a30d96162c2a04047912609640428329250e011c0ee81270101011e12c87f900d6088c023408186521dbc12c800f01de181470c885c80ef1a1c0d080a303be0f0c7219287034e10fc3f68327053e003a029c47503ae182c26d928700de130c6b683d080873b4c00784b50642010c3fc80c4808b20fc348801509ae2252016c02f0022001c306876d017200b40a786cf008a1f5c06a84b1100640fc296811b09e61edc0844045800e1b3c05c814f0156185409d80cb008a00a45b68e050a7614e42b380771185011612c80d5002a0ca494387f903ba132426283c5088a044a016c007005e00440168475000e13c40eb876d07aa011489d91cd08121eb426284b1064e42fc6e5857b044a144c3a840458172127406786cf0fae2fe4258402d8eda00b405c8545008a47343d680fb1639011624e83d50d22033a017c0a1008a02040cc8011005e014c05a80e1066e403462c845902be344c5ba81e702b22c8a029c001005f0114008802f0159011605080810022001c0768001018603fc00081d70c1a1db405587b7218a1bec02980b103821c543eb90cb1c9213cc022856f0ea2302c64540ff8172000406140ef8ff21dbc1cf8715130d03b641f800b01da2a14339889481db001c05c80ac81c7030c03840bb96da032a040c0110102028405d80c3a16e018a05dc001015b42dc54140818102001c05c8011014206540708ba08103001c05c876d002200b43db805380a601c4548871f14a9014e0298337000202ac76280ca80a7099458e402f800e02e400dc00b0aba2a1200ac259250e37d2008c0530022001c00d8abb00e2005455084211b4a108c3398c2711421b0c0178ad30e16281c3de8b6d132204fc29c90910cd206ac5b886da805f1eb4390883f0efa1c542cc859b07022c142158443001e0a9468b848300d61114082811c802b2aec39080c315a600543858a6b1b4a19cc5b68339067648b45b8802f155e278450881ab1a2100be6d28071157615143db8a551ee6035c86586c10aa227bc5088f168037014c1ea8011000e00bc00d8081016a02ac065870b01590206390883f0176038c210903915e6309c63082010b6618845828081223a3a4c0858d4c81c7039454d8d470e16205c7b88c4706720cec81c903103ca0dc41958bb481772a5455a802788422bcc61390311b1616cc3d0818706ca0ce419d80268103293c58282b71975010605d8a9a8037001c3eb80530b321c541c0800f033200bc0818011107e006c05a80ab02fa053c7b88c610966142c28e898d130a23a402080630322544c7ad86710bf6153c27a89db15d2031c07f80b08083053c05a80070fae166438a8381001e040c3b68041027a0d1c07f848502124d9c27985a2808315140a780ab04a203b402080b102a604247b485af0d91006e3eb85990e2a0e04007848302061df4390883f01c6006c81c80ef01021a340888c2715e61b0458286f9038a3a4a088ca93148a14dc309911d01d73d6c07540ef8fae166438a8381001e120c081876f028e128200dc7210efa1f5c2cc80e30e2a0e04081883f0eda03bc040801a81c720fc0108a9480371f5c2cc800f0906006a040c77d021603fc81c80810842) (ReplayFast.packedGroup 6 0x186c0998a430a1a0dc433d87b1100a155c0254035800e001401a8045026635a4000900d1c1646245368a2f072a186c541828f13360152022c36d006a001c002849d001200bc3f1800128ee4b544cd86b900a900d61288005093a01146b48505005e382c000918915223dc4722800d101a36b42208034808b141424e836d005f00048c48a9122aa20345be88bb0db228d464382e10ec61da443985371c1609ea006c80d1b5a0072002c49d00120034002858314ce045400383d5005e29449bb8a7b00c22b5c2368f71159e01640048a7b00c22b5c7b88471068e0f5424e80452726328401c80370112372c6fe8299085e168201bc0370b26003a01cc3d505a215c451a8bfa805f00240028583022a0f540038a67001a12740ef802f156e4e4c44a850515ae11b40de8acf14f61c54174842f085a3bf42cc85aa805f00242c1800714ce005c5b2861b005e29ec19a932110ee189c1d6402f8d0e077c1748061063201fc56b401791261a1c0ef8505080e0c640f582e9113246aa002c009093a001406683a50776294400b837f15560004546806115ae3dc485b81b300862b3a00bc009000a0eec52880cd001a007c56486310d0e0bcc0008acf151a1f8c1a3847115ae012400b840703a6004c3658050800b09440068009093a001c3908001151a00e4528805d0d22035c44a90390a0a2b5c00293931ee2351c865802f00ca14dc07540658a1206344b8812312521bf2017c4cb0a723c5c33486cb01d20474121850e800b002444a850515ae40e452880070e4229ec19a81431b1a00bc002808f00ce0692002c3a31b1a050c19a903901ae01945e788210ba6001443886190c2e1dac11d8cfd0435001681c80d7185a190443b86c1000a0aa2033c82102623754438870d0b6a00ea032c4b30c72249c476816d1835017601c800900022a34003805d15ae141430d80611336534a030c7e301310176004803914a200340008007093a3dc4022812500b301744118b1c808b0024546849d080e3b9401b8aab26b604e47dd8acf0b2612d4007801305a21b2ca8d8a35117d00e6004800d00022a340ef83cb00722b5c2828477112a131c55b831d007f080c83e4039801200340008a8d000e00e43488895007e29ec19a80bf00870f2c0ef85ad1dfa10bc06e403f8072042c004800d00022a34003825106fe4e4c5558f7126b604e4334816b01d2208c5f5850e8073042c004800d0002001c128899b1556005c53d81431b1a3dc49ad816a802f2aac546849d06da11c401c86cb0dae366c0d9840700262b3a006c00918e200240068583022a0f54533849d002e2b5c282832d14f60cd411a9321201a31cc33c865b01ee19640d48b0f1eb61b544ae846a802f042c004800d0b0604541ea8a67000e12742368acf002e29ec11a8bef028636342738639136e23b412e8677007d005e0ef866f08e20ba4687842f250e19dc77e811f15560a7485e86e6801b002402280cd077629440218ac9002e14143f1861b0152003200bc009008a03341dd8a510086007c33b8aab03b219bc0e989cb15921c0c56b80590c363a3c9cd847110ee0d541a9801f0c62002439a93a319d6132c00b80fc80b3002456b8045077629440ef80cd0086007c33b8aab073a014c23880590d960b8c9438feb0021016602280cd08e219bc00483bb14a2010c00f8677155604840e98051880e4f2c22888bb0b26014440193e7001d014e00480478002065a022c009000e0114687867709d62aaa022ca51173e1a0c4cd8aaa80870dfc33b8aaa807b08d40b0403b87420e54498803a80670e841ca8389126200cc01dc21b062e1b52019c23b1baa0dec078877e805f109c45082b7168100b636c86d7146a3adc119900f231247643b4854d0ace382c03d40258d722c7c015401d871227ac09b401b96fa021a00ac71508e20d1c5e8829100221f84290842b04da170a008c2c11ad90026004858300da004419480cd073a005412c805b08e201ca00ac0090776160c0368011019a007c52686310e060eec058839d0b060ca4045805b05e60d7c2388a4f0f5a3b4c0624011865200240668d8903be161c01286050ede007c34386fe801300240468019107e0024282808d002a004430d801b112a040200dc61b0325004600a801100121414054801a802b00242828011000e02e400a883f011a007402980670d3a220c440802d15e61eb401988930ede00f4271874d0e9e1484104822300d647446f480f30ca100b60218a6e803b14141b680a929a251ac0008a8115162a0c521870b04962f8c30d8546802b001c05c8893001200440468505116e00b400a83d50d3a220444183e7054a01a4032839f00fa224c343801d1c860f3442d81c3122200bc2108af3140e07ac328814903c603240e2890d013e129c256862705ae11ba017ca6f1526026c52d401d81b62b7c19a86b52969005600380090022023428294d1002a02e444988a1003a1eb402c803d02e9005605c8014805b001c05c80090022023428280a90ab6534402c8015003b2284000885b15162a0c52c87bd0a6e2d94701922d0da2147200ac0010029006e000801a803300b4282401180120044282861b00460112008c019001202342828011005e007430d803b21c629cc8e08a4080772ad48e08a4e803b141430d803b0f6e2db419d833514e629c400e8a568077)))) (q (q (ReplayFast.packedGroup 6 0x19ec0028009010e0eec003818f00e2062445d8c9722aa06b400780c701ea050c6ea8da306820cc2007c07107aa021c24e836d001e06cc065400580060044058800b066e001428280190cf6186c3f18877018e058407a928a800b000c00880b107760024043800b04a2001c24e818f00e222ec45e8af71a2606b433d9155000a1474031894912fa266c01783db0155004e2d88c7a802300240018087093a00442c1802900260f5400a80a900460114063401580260f540048003010e00442c18007005212740c78071117622f40d686cf22aa19e40d98015018d004e0048003010e0044014800b01b20cdc196845b018d00460048003010e005c00985050152008c00840138026005c0048003010e063c038801d018e2df445d8335035a118c36b86cf0c72010c8ec8dd50daa032c30f8b6c803b000c0388013002e0024043837f00c638b409c8c970312455400ac00f0195004e00b80090006001c02680cd0152063c009920b00c5004e0018009010e007c0038017019a02a40c78071002a01341e581d9015201c41ea80bd0196325c00940178012000c043800b066e005c0388505003a0046063801100c600ee8068a2e803b1f8c00c40178006002c00b8009010e007408b8b7c803b09441b6837f000a018a00bc00303be007c00380cd002e480c01f4017809a0cdc004818f00e23a2400acd3d02c500461e585ce800b04e468981288007001400180cd06da00242c183b90776004400a801d0152295430d8017159a0dfc95c8aaf0cee14dc8468d112312216c5b28f5b0da203a4057850f1d161c34116876910062044740817707ce1a4200ec005192e004200ac003002a00742c180cd0012000402d8a9106fe1f8ca3b401d800600240008a89240a030200ac0110006033400e8014805f4eec110884c803b160c000805b06fe02b200ac8b700a5004600183bb0b0603340048505002a004452a801d00860dfc95c401d8022000c00289fd002f1c0c61c4013880e00dc2c991f900ea0782008c003019a00541dd8583000a0db41ce82ab1f8a0044406805111790046238801f149a2b1c203801303be00dc365829523f20d340088075154d005628281450a0a000c00280cd001220340238cdf0db21b5c2c1836d093a000402d837f117a2a0c0598a34801f1c5422283d5093a0db41a38039146a30443d6859929f6003c215816f1ad9000e01783d5000e1c84002849d23120054099885b192e01241b88395002e25cc30d91d9027e05ec5b6887700ae012c00188f1034629e42b28883003a29cc04a8024803b11dc07983191b960d2c052400380060e5409f84a3121e0e84498838912b6295c10d8059007603dc00e8b888097000c1ca813f0946243c1d089310712256c1ea8721093a094410d805900760d9c34880a71a22007453884eb148100763118f8908d5005e00a802f000a325c40188050c36012442d813323120e241ca877f002e007423b863309f24fac53c8a65066a23c443b401d94fe29ac07c86de802f00143bf86d1211a2014401802f000e007423b863309f24fac53c8bf70832005a024c49d000e0f5464b885b026646241b6834708e2018430d838906e20e544ad890512e60124535804b23b240b409f86d516da0a1c02b846900ba1b3434a830304660b9a02ec61b211a01745b2853b0cf61da433680b714a9017634a830304f5015e30d80790da205547f0404b90063d7c3bf8dfd0e2a1b445e8908d03f60a445578abb0d0a224c0d8404990b64624099800700c20e8449883950712186c3908251003a476409f817b0006086c01d836714aa029c1bf802d9a222aba00ec8031ebe1dfc38a86d1211a07ec557801793361a4200ac005005e0f5424e8505003a005c535801514fe1b7c19a867901f2096c99040158a0a005c00e8a6b000a462401780070e420d1c23880151576369481c8d6b006a19cc1b88057072a25c4016902d23b204fc36a8cf5163e106c1b28509113a2784a8981ab009500b628288031ebe1dfc6fe8571033216540074017803a001401780070e420024155880d16fa22ec22286cb002e0db40168679009100b620380131dca01f200bc80d05560f54390849d002e0124406802d1175015640688bb035a462402a83890f8e3dc46088a3480ab203445d81ad12b6119c17094db00f501268c48a5f207235ac8ec8058802f203445d81ad0d96111400b84070092004c7728aa9149e4d84a358f7123b21234592401d8a0a00148c4802f000e1c8424e8251003a015444c8a7f1c1a017455d8d6b1d2a1c3402c405d8a0a29fc1ea8893080e46ac77281eb155e513c52a951b106a06b412d40558a0a0014003802f003a09448c48721068e11c400a8abb1ad619cc02a91d9201601661d08395126204fc623870f19ea086c1b340558a0a200c7af8dfd0ae2022401b401588e2141400484071dca4ae45578013002a19dc743401d84a2462424e880d16fa01440a18e0d003a1f1c6b5889f15de211a028c80d117606b4155825123120f5424e80490d2200d44a5895b0442119c36b8673025a402c13d4049901a22ec0d686cb088a101c0098ee515524d84170812880670cd4019400da312003201ad1891ad640e41c4402f800a127401a800114b200bc6b48a6d008b08d499086790af231ca017ca5923121274004836d005e141419687e310b6) (ReplayFast.packedGroup 5 0x52d40bd80c9014e38fc0974011801a02a4008400f8006003405a800101522a02006c0090006006c56e80070e4200340388ad7154229fc21083350ba2228c4e08e0b23122bcc89487c7003a0e541c48dd5125e1a5410d823505fa42d2006c0030036002400b800f002a007c5379045152a19e46a390390019007e00a801b002e10840018add101a0c2c5be801f1176228c22a86c10d860e541c488e115e624bc47a8761216a09d484d400f8036005c3188015003e000c00d800914de411428b800f0d0a20d4549401f8842000c56e830b16fa228c2298020802b006c0018add002a005a007c01b00062b7400b800700122a7453790451176003c36585890bb2024200dc0090006006c03894e715ae2a8457a84211146462457987c7003a007c55d86c3072a476402c813f205a27ca00fc00329ce002456b8aa100e21084451918915e61f1c00e801f1c16109404b833b061a0c140cd401f80062a840048ad729ce01c421088a323122bcc3e3801d23b218c400383950f4204fc30d94b502f603240538e3f005900760c084d303060e2200dc0090006006c00e819d016a021c0c780ab16fa22ec0d6845502fa3dc412991d903a10076001806d00360db40119189101a2df445d80270842309c5798c610b66007c049803512ca23d400e402796fa000400180e5152a402c02a40238012000c54e8ab708423dc46a381af184d007609890b51612426a00dc0090006006c0ce8087031e001c5be88bb01c21b2c1a386cf080e162408c810709421c541238593006e110c0b4806f169604740a6883a803718c41b6800300da006c00e9189184e008657985b3003f10841008ddd101a017c00f87a1061a109200ec00300da001c3908021102e22ec367802680370024001801d12da01b40038a9d0036325c2c4401d800601b400387210c620db400482511336000400d8421184e2bcc10085b3128e115400e9189101a007e02f87a11c1621cc19c87630262324200ec02126f62aaa00dc0090006001c1b68a9d150200c4549804116fa45541a384070272111401c8036802f000c00481850035005600180090ac6251c54e401180120452007c3351c1646246d68d8d252e04cc0d24005846a19e443b880f01a60dea001c003002200140148015001e02a401e80c6801f0054001800500520024043801101620eec003818f00e222ec45e81ad002e031c64b9155001d005e1dd8335046a089c273815d18e5005600180050052002400880b101b200643f19377018d00160048003010e004405883bb093a00141ea867b002a1414054861b0aae008c063811310ee096c07a83411b45005600180110162)) (q (ReplayFast.packedGroup 4 0x1c39085051146382c35e8af3222e3b04582400b8006000456e80070e4200342828009016a2a7453783350266382c8c4839512d6002c54a817f004a00ac33e80d10b99002e0068003016a002454e800115ba462453783351c1614148068133000e1c8430d803b000a2a4c52d803309d62912000c00d112e1414004800300da001c390800f0002004404380ab0c2a00543be8715048e053c5b2815b002e1024205841d0016121c1a385bd0ad2372c40190f9009e066408480131415005e0048011010e003c0068505000202ac0a7815b16ca185400a800300da001c12387150efa1c8444b836d116e005c00584870b7a15a440190f90332282c0ab8873235e043200bc00d0a0a1854001806d066e3a5c09a812b201a0d9438781da802b0034004818b02f205cc3ae8150802300040078009001a141400888b71b4a1084001806d0266228c35f918915e6020c1c48371072a0074491897323b204fc43b836302f62c241d98057061a3a42008c62f156d00060078003001a01b4003836d0a0a002444980a90002021c005840b066e186c1b2801910ee1c54123909b026a04ac104875509e6147c03181910cee34442a98b65014e043c4fd4001801a02a40078011001a1084001806d000e141409988a30d7e00044509189003a0e5430d91d9027e) (q (ReplayFast.packedGroup 2 0xde41478638800b000c0008add000e00342828009001e021c06383350032186c01d82470e2a0014031837d0051003e007800d00161084001800115ba001c39085050266228c35f918915e60e241ca801d124607f48068363049e0c3451984ad033e0ecc0e5400f801a00240008a7b066a002c210800315ba) (ReplayFast.packedGroup 0 0x800315ba0034282800b000a003c05580c70c2a0cd4894814f16ca))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2307197 : (runProg 6 (evenMask 217) (s2307197,get4 s2307197 0) p2307197).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2012 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h2 h26 h43 h51 h52 h58 h59 h60 h61 h64 h90 h107 h110 h112 h125 h128 h188
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2307197 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z2805,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z834 65),Z3972,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1477 u125 125),Z2040⟩,⟨⟨(R u71 Z302 71),(R u121 Z2936 121),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1025 u5 5),Z4077,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1570,(R u60 Z2239 60)⟩,⟨⟨Z512,Z3385,Z512,Z512⟩,Z1168,Z1705,Z2488⟩,⟨⟨(R u6 Z647 6),Z3691,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1349,(R Z1874 u5 5),Z2704⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u51 Z2823 51),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z878,Z3992,Z878,Z878⟩,(R u26 Z1494 26),(R u57 Z2081 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1055 u69 69),Z4101,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1590,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R Z552 u140 140),Z3469,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1198,Z1736,Z2541⟩,⟨⟨(R u7 Z695 7),Z3818,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u26 Z1377 26),(R u6 Z1909 6),Z2745⟩⟩,⟨⟨⟨(R Z164 u2 2),Z2862,(R Z164 u2 2),(R Z164 u2 2)⟩,⟨Z925,Z4017,Z925,Z925⟩,(R Z1532 u90 90),(R (R Z2141 u58 58) u170 170)⟩,⟨⟨(R u65 Z408 65),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1093 70),Z4136,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1635 u128 128),Z2346⟩,⟨⟨Z574,Z3521,Z574,Z574⟩,(R u57 Z1232 57),(R (R Z1797 u107 107) u115 115),Z2581⟩,⟨⟨(R u71 Z732 71),Z3918,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u60 Z1394 60),(R u70 Z1950 70),Z2764⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2901,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z981,Z4039,Z981,Z981⟩,Z1550,(R u43 Z2185 43)⟩,⟨⟨Z454,Z3323,Z454,Z454⟩,(R u7 Z1127 7),(R u65 Z1670 65),(R u112 Z2412 112)⟩,⟨⟨Z609,Z3611,Z609,Z609⟩,(R u26 Z1286 26),Z1839,(R (R (R (R u51 Z2615 51) u52 52) u59 59) u179 179)⟩,⟨⟨Z786,Z3950,Z786,Z786⟩,(R (R Z1450 u61 61) u157 157),(R u71 Z1997 71),Z2785⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z2809,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨Z845,Z3978,Z845,Z845⟩,Z1481,Z2049⟩,⟨⟨(R u71 Z310 71),(R u121 Z2943 121),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1032,Z4083,Z1032,Z1032⟩,Z1575,Z2264⟩,⟨⟨(R Z526 u107 107),Z3412,(R Z526 u107 107),(R Z526 u107 107)⟩,Z1176,(R Z1716 u2 2),(R u57 Z2497 57)⟩,⟨⟨(R u6 Z653 6),Z3743,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1360,Z1880,(R (R Z2722 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2835,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z896 u90 90),Z3998,(R Z896 u90 90),(R Z896 u90 90)⟩,(R u26 Z1500 26),(R u121 Z2100 121)⟩,⟨⟨(R u1 Z373 1),Z3202,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1063 6),Z4108,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R (R Z1611 u64 64) u160 160),Z2317⟩,⟨⟨Z556,Z3475,Z556,Z556⟩,Z1207,Z1744,Z2560⟩,⟨⟨(R u7 Z703 7),Z3866,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1381,(R u6 Z1918 6),(R Z2751 u125 125)⟩⟩,⟨⟨⟨Z190,(R (R (R Z2881 u52 52) u64 64) u184 184),Z190,Z190⟩,⟨(R Z947 u115 115),Z4021,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1536,Z2157⟩,⟨⟨Z421,Z3256,Z421,Z421⟩,⟨(R u70 Z1100 70),Z4149,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1639 u128 128),(R Z2353 u48 48)⟩,⟨⟨Z578,Z3545,Z578,Z578⟩,(R u121 Z1257 121),Z1803,Z2586⟩,⟨⟨Z751,Z3932,Z751,Z751⟩,Z1409,(R u7 Z1967 7),Z2768⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2908,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z992,Z4046,Z992,Z992⟩,Z1557,(R (R (R u43 Z2194 43) u59 59) u171 171)⟩,⟨⟨Z474,Z3351,Z474,Z474⟩,(R u71 Z1139 71),(R u65 Z1679 65),Z2424⟩,⟨⟨Z616,Z3633,Z616,Z616⟩,(R (R (R u26 Z1294 26) u58 58) u154 154),Z1844,(R (R (R (R u51 Z2619 51) u52 52) u59 59) u179 179)⟩,⟨⟨(R u1 Z800 1),Z3954,(R u1 Z800 1),(R u1 Z800 1)⟩,(R (R Z1454 u61 61) u157 157),(R u71 Z2003 71),Z2790⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u51 Z2813 51),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u26 Z854 26),Z3982,(R u26 Z854 26),(R u26 Z854 26)⟩,Z1485,Z2064⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u121 Z2978 121),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1039,Z4089,Z1039,Z1039⟩,Z1581,Z2277⟩,⟨⟨Z530,Z3422,Z530,Z530⟩,Z1186,Z1721,(R u57 Z2505 57)⟩,⟨⟨(R u70 Z670 70),Z3750,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1369,Z1886,Z2729⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2846,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u51 Z902 51),Z4006,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1511,Z2117⟩,⟨⟨(R u1 Z382 1),(R (R (R Z3208 u110 110) u125 125) u128 128),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1071 6),Z4114,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1616,(R (R Z2326 u110 110) u125 125)⟩,⟨⟨Z561,Z3495,Z561,Z561⟩,Z1214,(R u51 Z1749 51),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u71 Z717 71),Z3901,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u26 Z1386 26),(R u6 Z1924 6),Z2755⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2886,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z951,Z4028,Z951,Z951⟩,Z1540,(R Z2166 u110 110)⟩,⟨⟨(R u26 Z431 26),(R (R Z3260 u125 125) u128 128),(R u26 Z431 26),(R u26 Z431 26)⟩,⟨Z1110,Z4160,Z1110,Z1110⟩,(R u1 Z1649 1),(R u43 Z2395 43)⟩,⟨⟨Z590,Z3551,Z590,Z590⟩,(R Z1263 u90 90),(R (R Z1822 u52 52) u164 164),Z2590⟩,⟨⟨(R u112 Z769 112),Z3940,(R u112 Z769 112),(R u112 Z769 112)⟩,(R (R Z1425 u90 90) u124 124),(R u7 Z1974 7),Z2776⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u57 Z2926 57),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1000,Z4065,Z1000,Z1000⟩,Z1561,(R u43 Z2225 43)⟩,⟨⟨Z480,Z3372,Z480,Z480⟩,(R u71 Z1148 71),Z1687,(R u112 Z2470 112)⟩,⟨⟨Z625,Z3641,Z625,Z625⟩,Z1334,Z1849,Z2689⟩,⟨⟨(R u1 Z808 1),Z3958,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1459,Z2012,Z2794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u51 Z2818 51),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u26 Z863 26),Z3988,(R u26 Z863 26),(R u26 Z863 26)⟩,Z1490,(R u57 Z2074 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R (R Z3050 u107 107) u115 115) u124 124),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1048,Z4095,Z1048,Z1048⟩,Z1585,Z2289⟩,⟨⟨Z538,Z3441,Z538,Z538⟩,Z1191,Z1727,(R u121 Z2523 121)⟩,⟨⟨Z686,Z3811,Z686,Z686⟩,Z1373,Z1895,Z2736⟩⟩,⟨⟨⟨Z141,(R Z2855 u115 115),Z141,Z141⟩,⟨(R u51 Z911 51),Z4012,(R u51 Z911 51),(R u51 Z911 51)⟩,Z1523,Z2130⟩,⟨⟨(R u65 Z396 65),Z3231,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1077 6),Z4121,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1625,Z2335⟩,⟨⟨Z566,Z3505,Z566,Z566⟩,(R u57 (R u26 Z1225 26) 57),(R u51 (R u43 Z1760 43) 51),Z2573⟩,⟨⟨(R u71 Z726 71),Z3910,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u60 (R u26 Z1390 26) 60),(R u70 Z1938 70),Z2759⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2892,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R (R Z973 u52 52) u148 148),Z4034,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,Z1545,(R u43 Z2174 43)⟩,⟨⟨(R u26 Z440 26),Z3318,(R u26 Z440 26),(R u26 Z440 26)⟩,⟨(R u7 Z1120 7),Z4167,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u1 Z1656 1),(R u43 Z2401 43)⟩,⟨⟨Z599,Z3606,Z599,Z599⟩,(R u26 Z1274 26),Z1828,(R u51 Z2606 51)⟩,⟨⟨Z777,Z3944,Z777,Z777⟩,Z1431,(R u71 Z1988 71),Z2781⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u121 Z2930 121),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1004,Z4072,Z1004,Z1004⟩,Z1565,(R u43 Z2232 43)⟩,⟨⟨(R u43 Z493 43),Z3378,(R u43 Z493 43),(R u43 Z493 43)⟩,(R u71 Z1155 71),Z1698,(R (R u112 (R Z2484 u110 110) 112) u128 128)⟩,⟨⟨(R u6 Z638 6),Z3668,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1345 u59 59) u155 155),Z1854,(R (R Z2697 u115 115) u124 124)⟩,⟨⟨(R u65 Z824 65),Z3966,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1466,(R Z2033 u48 48),Z2801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2806,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z835 65),Z3975,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1478 u125 125),(R u112 Z2042 112)⟩,⟨⟨(R u71 Z303 71),(R u121 Z2937 121),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1027 u5 5),Z4078,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1571,(R u60 Z2243 60)⟩,⟨⟨(R Z522 u107 107),Z3386,(R Z522 u107 107),(R Z522 u107 107)⟩,Z1170,Z1707,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R u6 Z648 6),Z3694,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1350,(R Z1875 u5 5),Z2706⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u51 Z2824 51),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z884,Z3993,Z884,Z884⟩,Z1496,(R u57 Z2083 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1056 u69 69),Z4102,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1595,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R Z553 u140 140),Z3470,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1200,Z1741,Z2547⟩,⟨⟨(R u7 Z697 7),Z3823,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u26 Z1378 26),(R u6 Z1912 6),(R Z2747 u125 125)⟩⟩,⟨⟨⟨Z187,Z2863,Z187,Z187⟩,⟨Z926,Z4018,Z926,Z926⟩,(R Z1533 u90 90),(R (R Z2142 u58 58) u170 170)⟩,⟨⟨(R u65 Z409 65),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1095 70),Z4138,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1636 u128 128),Z2348⟩,⟨⟨Z575,Z3522,Z575,Z575⟩,(R u57 Z1234 57),(R (R Z1798 u107 107) u115 115),Z2582⟩,⟨⟨Z735,Z3922,Z735,Z735⟩,(R u60 Z1395 60),(R Z1952 u110 110),Z2765⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2904,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z984,Z4041,Z984,Z984⟩,Z1552,(R u43 Z2188 43)⟩,⟨⟨Z460,Z3325,Z460,Z460⟩,(R u7 Z1129 7),(R u65 Z1673 65),(R u112 Z2416 112)⟩,⟨⟨Z610,Z3612,Z610,Z610⟩,(R (R (R u26 Z1291 26) u58 58) u154 154),Z1841,(R (R (R (R u51 Z2616 51) u52 52) u59 59) u179 179)⟩,⟨⟨Z792,Z3951,Z792,Z792⟩,(R (R Z1451 u61 61) u157 157),(R u71 Z1999 71),Z2786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2810,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u26 Z847 26),Z3979,(R u26 Z847 26),(R u26 Z847 26)⟩,(R u26 Z1482 26),(R u112 Z2051 112)⟩,⟨⟨(R u71 Z311 71),(R u121 Z2944 121),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1034,Z4085,Z1034,Z1034⟩,Z1576,(R u112 Z2267 112)⟩,⟨⟨Z527,Z3413,Z527,Z527⟩,Z1178,(R Z1717 u2 2),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R u70 Z661 70),Z3745,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1365,Z1881,(R (R Z2724 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2836,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z897 u90 90),Z4001,(R Z897 u90 90),(R Z897 u90 90)⟩,Z1505,(R u121 Z2107 121)⟩,⟨⟨(R u1 Z376 1),(R (R (R Z3205 u110 110) u125 125) u128 128),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1065 6),Z4109,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R (R Z1612 u64 64) u160 160),Z2320⟩,⟨⟨Z557,Z3488,Z557,Z557⟩,Z1210,Z1745,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨(R u7 Z704 7),Z3868,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u60 Z1382 60),(R u6 Z1920 6),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z2882 u52 52) u184 184),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z948 u115 115),Z4023,(R Z948 u115 115),(R Z948 u115 115)⟩,Z1537,Z2158⟩,⟨⟨(R u26 Z424 26),Z3257,(R u26 Z424 26),(R u26 Z424 26)⟩,⟨(R u70 Z1102 70),Z4151,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1640,Z2382⟩,⟨⟨Z579,Z3546,Z579,Z579⟩,(R u121 Z1258 121),Z1804,Z2587⟩,⟨⟨(R Z761 u48 48),Z3936,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1418,(R u7 Z1968 7),Z2770⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z2909 u128 128),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z995,Z4047,Z995,Z995⟩,Z1558,(R (R (R u43 Z2195 43) u59 59) u171 171)⟩,⟨⟨Z475,Z3352,Z475,Z475⟩,(R u71 Z1142 71),(R u65 Z1681 65),(R Z2434 u107 107)⟩,⟨⟨Z618,Z3635,Z618,Z618⟩,(R (R (R u26 Z1295 26) u58 58) u154 154),Z1846,(R (R (R u51 Z2620 51) u59 59) u179 179)⟩,⟨⟨(R u1 Z802 1),Z3955,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1455,(R u71 Z2004 71),Z2791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2814,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u26 Z856 26),Z3985,(R u26 Z856 26),(R u26 Z856 26)⟩,(R u26 Z1486 26),(R u57 (R u43 Z2067 43) 57)⟩,⟨⟨Z315,(R u121 Z2980 121),Z315,Z315⟩,⟨Z1041,Z4090,Z1041,Z1041⟩,Z1582,Z2280⟩,⟨⟨Z532,Z3424,Z532,Z532⟩,Z1187,Z1722,(R u57 Z2506 57)⟩,⟨⟨(R u70 Z673 70),Z3756,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1370,Z1889,Z2730⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2847,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u51 Z905 51),Z4007,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1516,Z2122⟩,⟨⟨(R u1 Z383 1),(R (R Z3209 u110 110) u125 125),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1073 6),Z4116,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1619,(R (R Z2327 u110 110) u125 125)⟩,⟨⟨Z563,Z3498,Z563,Z563⟩,Z1216,(R u43 Z1751 43),(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R u71 Z720 71),Z3902,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u26 Z1387 26),(R u6 Z1925 6),Z2756⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2888,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z952,Z4030,Z952,Z952⟩,Z1541,Z2167⟩,⟨⟨(R u26 Z433 26),(R (R Z3261 u125 125) u128 128),(R u26 Z433 26),(R u26 Z433 26)⟩,⟨(R u7 Z1113 7),Z4161,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u1 Z1650 1),Z2396⟩,⟨⟨Z592,Z3598,Z592,Z592⟩,(R u26 Z1270 26),(R (R Z1823 u52 52) u164 164),Z2591⟩,⟨⟨Z771,Z3941,Z771,Z771⟩,(R (R Z1427 u90 90) u124 124),(R u7 Z1976 7),Z2777⟩⟩,⟨⟨⟨(R u7 Z292 7),(R u57 Z2927 57),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1001,Z4066,Z1001,Z1001⟩,Z1562,(R u60 (R u43 Z2226 43) 60)⟩,⟨⟨(R u43 Z481 43),Z3373,(R u43 Z481 43),(R u43 Z481 43)⟩,(R u71 Z1150 71),Z1693,(R u112 Z2479 112)⟩,⟨⟨(R Z627 u69 69),Z3661,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1336,Z1850,Z2692⟩,⟨⟨(R u1 Z811 1),Z3961,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1460,Z2014,Z2796⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u51 Z2819 51),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z868 u2 2),Z3989,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1491,(R u57 (R u43 Z2076 43) 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3158,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1051 u69 69),Z4097,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1586,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z540,Z3443,Z540,Z540⟩,Z1193,Z1730,(R u121 Z2531 121)⟩,⟨⟨(R u7 Z688 7),Z3813,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1374,(R Z1900 u69 69),Z2738⟩⟩,⟨⟨⟨Z161,(R Z2857 u115 115),Z161,Z161⟩,⟨(R u51 Z913 51),Z4013,(R u51 Z913 51),(R u51 Z913 51)⟩,(R Z1528 u90 90),Z2135⟩,⟨⟨(R u65 Z399 65),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1086 70),Z4122,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1627,Z2336⟩,⟨⟨Z567,Z3506,Z567,Z567⟩,(R u57 (R u26 Z1226 26) 57),(R u51 (R u43 Z1763 43) 51),Z2578⟩,⟨⟨(R u71 Z727 71),Z3912,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u60 (R u26 Z1391 26) 60),(R u70 Z1941 70),Z2760⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2895,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R (R Z975 u52 52) u148 148),Z4035,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,Z1546,(R u43 Z2179 43)⟩,⟨⟨(R Z443 u2 2),Z3319,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u7 Z1122 7),(R u1 Z1658 1),(R Z2406 u48 48)⟩,⟨⟨(R Z601 u5 5),Z3608,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u26 Z1275 26),Z1833,(R u51 Z2607 51)⟩,⟨⟨(R u112 Z778 112),Z3945,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1433,(R u71 Z1991 71),Z2782⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u121 Z2932 121),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1013,Z4073,Z1013,Z1013⟩,Z1566,(R u60 (R u43 Z2233 43) 60)⟩,⟨⟨Z495,Z3380,Z495,Z495⟩,(R u71 Z1156 71),Z1699,(R (R u112 (R Z2485 u110 110) 112) u128 128)⟩,⟨⟨(R u6 Z641 6),Z3670,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1346 u59 59) u155 155),Z1860,(R (R Z2698 u115 115) u124 124)⟩,⟨⟨(R u65 Z826 65),Z3969,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1468,(R Z2035 u48 48),Z2802⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u51 Z2807 51),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z837 65),Z3976,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1479 u125 125),(R u112 Z2045 112)⟩,⟨⟨(R u71 Z308 71),(R u121 Z2938 121),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1028 u5 5),Z4079,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1572,(R u112 Z2260 112)⟩,⟨⟨(R Z524 u107 107),Z3388,(R Z524 u107 107),(R Z524 u107 107)⟩,Z1172,Z1710,(R u57 Z2493 57)⟩,⟨⟨(R u6 Z650 6),Z3696,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1353,(R Z1876 u5 5),Z2707⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2830,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z892 u90 90),Z3994,(R Z892 u90 90),(R Z892 u90 90)⟩,Z1497,(R u121 Z2096 121)⟩,⟨⟨Z368,(R (R (R Z3183 u58 58) u61 61) u190 190),Z368,Z368⟩,⟨Z1057,Z4104,Z1057,Z1057⟩,(R (R Z1609 u64 64) u160 160),Z2313⟩,⟨⟨Z554,Z3471,Z554,Z554⟩,Z1202,Z1742,Z2548⟩,⟨⟨(R u7 Z700 7),Z3824,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u60 (R u26 Z1379 26) 60),(R u6 Z1914 6),(R Z2748 u125 125)⟩⟩,⟨⟨⟨Z188,Z2869,Z188,Z188⟩,⟨Z929,Z4019,Z929,Z929⟩,Z1534,(R (R Z2143 u58 58) u170 170)⟩,⟨⟨(R u65 Z411 65),Z3254,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1097 70),Z4139,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1637 u128 128),(R Z2351 u48 48)⟩,⟨⟨Z576,Z3524,Z576,Z576⟩,(R u57 Z1235 57),Z1799,Z2583⟩,⟨⟨Z739,Z3926,Z739,Z739⟩,Z1406,Z1958,Z2766⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z2906 u128 128),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z986,Z4043,Z986,Z986⟩,Z1553,(R (R (R u43 Z2191 43) u59 59) u171 171)⟩,⟨⟨(R Z468 u90 90),Z3327,(R Z468 u90 90),(R Z468 u90 90)⟩,(R u7 Z1130 7),(R u65 Z1675 65),(R u112 Z2418 112)⟩,⟨⟨Z612,Z3613,Z612,Z612⟩,(R (R (R u26 Z1292 26) u58 58) u154 154),Z1842,(R (R (R u51 Z2617 51) u52 52) u179 179)⟩,⟨⟨(R u1 Z795 1),Z3952,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1452 u61 61) u157 157),(R u71 Z2000 71),Z2787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u51 Z2811 51),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z849,Z3980,Z849,Z849⟩,Z1483,(R u112 Z2054 112)⟩,⟨⟨(R u71 Z312 71),(R (R u121 Z2945 121) u125 125),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1035,Z4086,Z1035,Z1035⟩,Z1578,(R (R Z2273 u107 107) u124 124)⟩,⟨⟨Z528,Z3415,Z528,Z528⟩,Z1181,(R Z1718 u2 2),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R u70 Z664 70),Z3746,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1366,Z1883,(R (R Z2725 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2840,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z898,Z4002,Z898,Z898⟩,Z1509,(R u121 Z2109 121)⟩,⟨⟨(R u1 Z377 1),(R (R Z3206 u125 125) u128 128),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1067 6),Z4111,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R (R Z1613 u64 64) u160 160),(R (R Z2323 u110 110) u125 125)⟩,⟨⟨Z559,Z3489,Z559,Z559⟩,Z1212,Z1746,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨(R u7 Z706 7),Z3897,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u60 Z1384 60),(R u6 Z1921 6),Z2753⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z949 u115 115),Z4025,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1538,(R Z2164 u110 110)⟩,⟨⟨Z425,(R (R Z3258 u125 125) u128 128),Z425,Z425⟩,⟨(R u70 Z1103 70),Z4152,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u1 Z1644 1),(R u43 Z2393 43)⟩,⟨⟨Z580,Z3547,Z580,Z580⟩,(R u121 Z1260 121),Z1806,Z2588⟩,⟨⟨(R Z763 u48 48),Z3938,(R Z763 u48 48),(R Z763 u48 48)⟩,(R (R Z1423 u90 90) u124 124),(R u7 Z1971 7),Z2771⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z2910 u128 128),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z998,Z4063,Z998,Z998⟩,Z1559,(R (R (R u43 Z2196 43) u59 59) u171 171)⟩,⟨⟨Z477,Z3353,Z477,Z477⟩,(R u71 Z1144 71),(R u65 Z1682 65),(R u112 Z2466 112)⟩,⟨⟨Z619,Z3637,Z619,Z619⟩,Z1322,Z1847,Z2685⟩,⟨⟨(R u1 Z804 1),Z3956,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1456,Z2005,Z2792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2815,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z858,Z3986,Z858,Z858⟩,(R u26 Z1487 26),(R u57 Z2070 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z2998 u90 90) u124 124),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1043,Z4091,Z1043,Z1043⟩,Z1583,Z2283⟩,⟨⟨Z534,Z3425,Z534,Z534⟩,Z1189,Z1724,(R u121 Z2519 121)⟩,⟨⟨(R u70 Z676 70),Z3757,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1371,Z1890,Z2732⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z2853 u115 115),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u51 Z907 51),Z4008,(R u51 Z907 51),(R u51 Z907 51)⟩,Z1517,Z2124⟩,⟨⟨(R u1 Z386 1),(R (R Z3210 u110 110) u128 128),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1074 6),Z4118,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1621,(R Z2328 u125 125)⟩,⟨⟨Z564,Z3500,Z564,Z564⟩,(R u57 (R u26 Z1220 26) 57),(R u51 Z1752 51),Z2568⟩,⟨⟨(R u71 Z721 71),Z3904,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u60 (R u26 Z1388 26) 60),(R Z1926 u166 166),Z2757⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2889,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z957,Z4031,Z957,Z957⟩,Z1543,(R Z2168 u110 110)⟩,⟨⟨Z434,(R Z3263 u125 125),Z434,Z434⟩,⟨(R u7 Z1116 7),Z4163,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u1 Z1653 1),Z2398⟩,⟨⟨Z593,Z3602,Z593,Z593⟩,(R u26 Z1271 26),(R (R Z1824 u52 52) u164 164),Z2592⟩,⟨⟨(R u112 Z772 112),Z3942,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1428,(R u7 Z1977 7),Z2778⟩⟩,⟨⟨⟨(R u7 Z294 7),(R u57 Z2928 57),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1002,Z4068,Z1002,Z1002⟩,Z1563,(R u43 Z2227 43)⟩,⟨⟨(R u43 Z484 43),Z3375,(R u43 Z484 43),(R u43 Z484 43)⟩,(R u71 Z1152 71),Z1695,(R (R u112 (R Z2482 u110 110) 112) u128 128)⟩,⟨⟨(R Z628 u69 69),Z3663,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1339,Z1851,(R (R Z2694 u115 115) u124 124)⟩,⟨⟨(R Z814 u145 145),Z3962,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1462,Z2017,Z2797⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2820,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z872,Z3990,Z872,Z872⟩,(R u26 Z1492 26),(R u57 (R u43 Z2078 43) 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3178,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1053 u69 69),Z4098,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1587,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R Z550 u140 140),Z3445,(R Z550 u140 140),(R Z550 u140 140)⟩,Z1194,Z1731,(R u121 Z2532 121)⟩,⟨⟨(R u7 Z691 7),Z3816,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1375,(R Z1901 u69 69),Z2739⟩⟩,⟨⟨⟨(R Z162 u2 2),(R Z2858 u115 115),(R Z162 u2 2),(R Z162 u2 2)⟩,⟨(R u51 Z916 51),Z4014,(R u51 Z916 51),(R u51 Z916 51)⟩,(R Z1529 u90 90),(R (R Z2138 u58 58) u170 170)⟩,⟨⟨(R u65 Z402 65),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1089 70),Z4133,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1630,Z2337⟩,⟨⟨Z569,Z3517,Z569,Z569⟩,(R u57 Z1229 57),Z1773,Z2579⟩,⟨⟨(R u71 Z729 71),Z3914,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1392,(R u70 Z1944 70),Z2761⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2897,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R (R Z976 u52 52) u148 148),Z4036,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,Z1547,(R u43 Z2181 43)⟩,⟨⟨Z448,Z3320,Z448,Z448⟩,(R u7 Z1124 7),(R u1 Z1659 1),(R u112 Z2410 112)⟩,⟨⟨(R Z602 u5 5),Z3609,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u26 Z1277 26),Z1836,(R u51 Z2610 51)⟩,⟨⟨(R u112 Z781 112),Z3946,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1439,(R u71 Z1993 71),Z2783⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u121 Z2933 121),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1019,Z4075,Z1019,Z1019⟩,Z1567,(R u60 Z2237 60)⟩,⟨⟨Z503,Z3382,Z503,Z503⟩,Z1158,Z1701,(R (R u112 Z2486 112) u128 128)⟩,⟨⟨(R u6 Z642 6),Z3689,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1347 u59 59) u155 155),Z1866,Z2700⟩,⟨⟨(R u65 Z830 65),Z3970,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1471,Z2038,Z2803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2808,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z840,Z3977,Z840,Z840⟩,(R Z1480 u125 125),(R u112 Z2048 112)⟩,⟨⟨(R u71 Z309 71),(R u121 Z2942 121),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1029 u5 5),Z4081,(R Z1029 u5 5),(R Z1029 u5 5)⟩,Z1573,(R u112 Z2262 112)⟩,⟨⟨(R Z525 u107 107),Z3390,(R Z525 u107 107),(R Z525 u107 107)⟩,Z1174,(R Z1715 u2 2),(R u57 Z2496 57)⟩,⟨⟨(R u6 Z651 6),Z3742,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1357,(R Z1878 u5 5),(R (R Z2721 u61 61) u181 181)⟩⟩,⟨⟨⟨Z88,Z2834,Z88,Z88⟩,⟨(R Z895 u90 90),Z3997,(R Z895 u90 90),(R Z895 u90 90)⟩,(R u26 Z1499 26),(R u121 Z2098 121)⟩,⟨⟨(R u1 Z370 1),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1060 6),Z4106,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R (R Z1610 u64 64) u160 160),Z2315⟩,⟨⟨Z555,Z3472,Z555,Z555⟩,Z1204,Z1743,Z2551⟩,⟨⟨(R u7 Z701 7),Z3854,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1380,(R u6 Z1915 6),(R Z2750 u125 125)⟩⟩,⟨⟨⟨Z189,(R (R (R Z2880 u52 52) u64 64) u184 184),Z189,Z189⟩,⟨Z935,Z4020,Z935,Z935⟩,Z1535,Z2145⟩,⟨⟨Z417,Z3255,Z417,Z417⟩,⟨(R u70 Z1099 70),Z4148,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1638 u128 128),(R Z2352 u48 48)⟩,⟨⟨Z577,Z3525,Z577,Z577⟩,(R u121 Z1255 121),Z1800,Z2584⟩,⟨⟨Z745,Z3930,Z745,Z745⟩,Z1407,(R u7 Z1965 7),Z2767⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z2907 u128 128),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z990,Z4044,Z990,Z990⟩,Z1555,(R (R (R u43 Z2193 43) u59 59) u171 171)⟩,⟨⟨(R Z472 u90 90),Z3328,(R Z472 u90 90),(R Z472 u90 90)⟩,(R Z1132 u151 151),(R u65 Z1676 65),Z2422⟩,⟨⟨Z613,Z3632,Z613,Z613⟩,(R (R (R u26 Z1293 26) u58 58) u154 154),Z1843,(R (R (R (R u51 Z2618 51) u52 52) u59 59) u179 179)⟩,⟨⟨(R u1 Z798 1),Z3953,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1453 u61 61) u157 157),(R u71 Z2002 71),Z2788⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u51 Z2812 51),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u26 Z850 26),Z3981,(R u26 Z850 26),(R u26 Z850 26)⟩,Z1484,Z2060⟩,⟨⟨(R u71 Z313 71),(R u121 Z2977 121),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1037,Z4088,Z1037,Z1037⟩,Z1579,Z2276⟩,⟨⟨Z529,Z3417,Z529,Z529⟩,Z1184,Z1720,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R u70 Z667 70),Z3749,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1368,Z1884,(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2841,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z900,Z4005,Z900,Z900⟩,Z1510,(R Z2112 u107 107)⟩,⟨⟨(R u1 Z379 1),(R (R (R Z3207 u110 110) u125 125) u128 128),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1069 6),Z4112,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1615,(R (R Z2325 u110 110) u125 125)⟩,⟨⟨Z560,Z3491,Z560,Z560⟩,Z1213,(R u43 Z1748 43),(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R u71 Z714 71),Z3898,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u60 Z1385 60),(R u6 Z1923 6),Z2754⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z950 u115 115),Z4027,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1539,(R Z2165 u110 110)⟩,⟨⟨Z428,(R (R Z3259 u125 125) u128 128),Z428,Z428⟩,⟨Z1105,Z4158,Z1105,Z1105⟩,(R u1 Z1647 1),(R u43 Z2394 43)⟩,⟨⟨Z586,Z3550,Z586,Z586⟩,(R u121 Z1261 121),(R (R Z1820 u52 52) u164 164),Z2589⟩,⟨⟨Z768,Z3939,Z768,Z768⟩,(R (R Z1424 u90 90) u124 124),(R u7 Z1973 7),Z2775⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z2911 u128 128),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z999,Z4064,Z999,Z999⟩,Z1560,Z2223⟩,⟨⟨(R u43 Z478 43),Z3359,(R u43 Z478 43),(R u43 Z478 43)⟩,(R u71 Z1146 71),(R u65 Z1684 65),(R u112 Z2468 112)⟩,⟨⟨Z622,Z3639,Z622,Z622⟩,Z1333,Z1848,Z2686⟩,⟨⟨(R u1 Z806 1),Z3957,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1457,Z2011,Z2793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u51 Z2817 51),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u26 Z860 26),Z3987,(R u26 Z860 26),(R u26 Z860 26)⟩,(R u26 Z1488 26),(R u57 Z2072 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u121 Z3038 121),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1045,Z4093,Z1045,Z1045⟩,Z1584,Z2287⟩,⟨⟨Z535,Z3427,Z535,Z535⟩,Z1190,Z1725,(R u121 Z2522 121)⟩,⟨⟨(R Z682 u110 110),Z3810,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1372,Z1892,Z2733⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z2854 u115 115),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z909,Z4011,Z909,Z909⟩,Z1522,Z2126⟩,⟨⟨(R Z391 u137 137),Z3211,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u6 Z1076 6),Z4119,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1624,Z2334⟩,⟨⟨Z565,Z3501,Z565,Z565⟩,(R u57 (R u26 Z1223 26) 57),(R u51 (R u43 Z1754 43) 51),Z2570⟩,⟨⟨(R u71 Z723 71),Z3906,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u26 Z1389 26),(R u70 Z1935 70),Z2758⟩⟩,⟨⟨⟨(R u6 (R (R Z264 u2 2) u5 5) 6),Z2891,(R u6 (R (R Z264 u2 2) u5 5) 6),(R u6 (R (R Z264 u2 2) u5 5) 6)⟩,⟨Z963,Z4033,Z963,Z963⟩,Z1544,(R Z2169 u110 110)⟩,⟨⟨(R u26 Z437 26),Z3317,(R u26 Z437 26),(R u26 Z437 26)⟩,⟨(R u7 Z1118 7),Z4164,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u1 Z1655 1),(R u43 Z2399 43)⟩,⟨⟨Z596,Z3603,Z596,Z596⟩,(R u26 Z1272 26),(R (R Z1825 u52 52) u164 164),Z2593⟩,⟨⟨(R u112 Z775 112),Z3943,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1430,(R u7 Z1978 7),Z2780⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1003,Z4070,Z1003,Z1003⟩,Z1564,(R u60 (R u43 Z2231 43) 60)⟩,⟨⟨(R u43 Z490 43),Z3376,(R u43 Z490 43),(R u43 Z490 43)⟩,(R u71 Z1153 71),Z1696,(R u112 (R Z2483 u110 110) 112)⟩,⟨⟨Z633,Z3665,Z633,Z633⟩,(R (R Z1344 u59 59) u155 155),Z1852,(R (R Z2695 u115 115) u124 124)⟩,⟨⟨(R u65 Z821 65),Z3965,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1465,Z2023,Z2800⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2821,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z875,Z3991,Z875,Z875⟩,(R u26 Z1493 26),(R u57 (R u43 Z2080 43) 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1054 u69 69),Z4100,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1589,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R Z551 u140 140),Z3446,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1196,Z1733,(R Z2537 u115 115)⟩,⟨⟨(R u7 Z694 7),Z3817,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u26 Z1376 26),Z1905,Z2742⟩⟩,⟨⟨⟨(R Z163 u2 2),Z2859,(R Z163 u2 2),(R Z163 u2 2)⟩,⟨Z919,Z4015,Z919,Z919⟩,(R Z1530 u90 90),(R (R Z2140 u58 58) u170 170)⟩,⟨⟨(R u65 Z405 65),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1091 70),Z4135,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1634,Z2339⟩,⟨⟨Z572,Z3519,Z572,Z572⟩,(R u57 Z1231 57),(R (R Z1796 u107 107) u115 115),Z2580⟩,⟨⟨(R u71 Z730 71),Z3916,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u60 Z1393 60),(R u70 Z1947 70),Z2762⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2898,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R (R Z977 u52 52) u148 148),Z4037,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,Z1549,(R u43 Z2183 43)⟩,⟨⟨Z451,Z3321,Z451,Z451⟩,(R u7 Z1126 7),(R Z1661 u161 161),(R u112 Z2411 112)⟩,⟨⟨(R Z604 u5 5),Z3610,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u26 Z1280 26),Z1837,(R u51 Z2613 51)⟩,⟨⟨(R u112 Z784 112),Z3949,(R u112 Z784 112),(R u112 Z784 112)⟩,(R Z1449 u157 157),(R u71 Z1994 71),Z2784⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u121 Z2934 121),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1022,Z4076,Z1022,Z1022⟩,Z1569,Z2238⟩,⟨⟨Z506,Z3384,Z506,Z506⟩,Z1163,Z1704,(R (R u112 (R Z2487 u110 110) 112) u128 128)⟩,⟨⟨(R u6 Z644 6),Z3690,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1348 u59 59) u155 155),Z1869,Z2703⟩,⟨⟨(R u65 Z832 65),Z3971,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1476 u125 125),(R u112 Z2039 112),Z2804⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2307197 ok2307197)
