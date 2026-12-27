import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2161839 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 16040911055) (lf 286725) (lf 286725)) (node (lf 2617548835) (lf 12885426183) (lf 2617548835) (lf 2617548835)) (lf 4362592303) (lf 122610110882003)) (node (node (lf 647199) (lf 8523735103) (lf 647199) (lf 647199)) (node (lf 26391030841380) (lf 139648178307096) (lf 26391030841380) (lf 26391030841380)) (lf 15235326147) (lf 69825498701915)) (node (node (lf 2080579607) (lf 3162391) (lf 2080579607) (lf 2080579607)) (node (lf 12819243183) (lf 119861129461846) (lf 12819243183) (lf 12819243183)) (lf 40136872591368) (lf 15369789635)) (node (node (lf 1286173) (lf 3195245) (lf 1286173) (lf 1286173)) (lf 136901614280857) (lf 14027448519) (lf 136904835670185))) (node (node (node (lf 73733) (lf 62129789599792) (lf 73733) (lf 73733)) (node (lf 29140078338083) (lf 16107233392) (lf 29140078338083) (lf 29140078338083)) (lf 140200551866543) (lf 136903762043093)) (node (node (lf 401425) (lf 17249067201) (lf 401425) (lf 401425)) (node (lf 128105521225897) (lf 109963242962996) (lf 128105521225897) (lf 128105521225897)) (lf 97926090784102505085681668) (lf 123710025195735)) (node (node (lf 18143619768341) (lf 3227941) (lf 18143619768341) (lf 18143619768341)) (node (lf 62126769446953) (lf 136354475212896) (lf 62126769446953) (lf 62126769446953)) (lf 128107132035209) (lf 130307497681093)) (node (node (lf 846764701413228692) (lf 57349) (lf 846764701413228692) (lf 846764701413228692)) (lf 279256166205571098) (lf 62127843418185) (lf 15235375275))) (node (node (node (lf 1630343) (lf 8892402629997261095088) (lf 1630343) (lf 1630343)) (node (lf 125905692598437) (lf 13422960712) (lf 125905692598437) (lf 125905692598437)) (lf 35738289045536) (lf 136904298930329)) (node (node (lf 12013723795) (lf 9482770504547611443392) (lf 12013723795) (lf 12013723795)) (node (lf 12550758563) (lf 125356808634426) (lf 12550758563) (lf 12550758563)) (lf 8412670172896167501956) (lf 9371954918371161194702)) (node (node (lf 119307817394325) (lf 3195197) (lf 119307817394325) (lf 119307817394325)) (lf 12550824099) (lf 13758980291) (lf 131407277777123)) (node (node (lf 12819095707) (lf 12885426181) (lf 12819095707) (lf 12819095707)) (lf 1548349) (lf 8855446076609906933904) (lf 15906676941))) (node (node (node (lf 630829) (lf 136904768684216) (lf 630829) (lf 630829)) (node (lf 6912532515) (lf 16644186232) (lf 6912532515) (lf 6912532515)) (lf 141300197695665) (lf 122060489179290)) (node (node (lf 86321931657363) (lf 3195149) (lf 86321931657363) (lf 86321931657363)) (node (lf 12685025453) (lf 117661166649416) (lf 12685025453) (lf 12685025453)) (lf 127007083520195) (lf 141302345490649)) (node (node (lf 10404368998033204142098) (lf 3244363) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103915996881045) (lf 13758980293) (lf 128108608659625)) (node (node (lf 87046200935750735069642768) (lf 16107044869) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 12685107381) (lf 5704810516) (lf 69826572574767)))) (node (node (node (node (lf 9518817198302440767492) (lf 140203773452495) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11476967587) (lf 14227767303) (lf 11476967587) (lf 11476967587)) (lf 69823350956063) (lf 119311441649815)) (node (node (lf 1433745) (lf 141304358887647) (lf 1433745) (lf 1433745)) (node (lf 97318121824421) (lf 109962437656616) (lf 97318121824421) (lf 97318121824421)) (lf 14161633475) (lf 53332690001951)) (node (node (lf 47830836371475) (lf 3162395) (lf 47830836371475) (lf 47830836371475)) (node (lf 16040452267) (lf 131955757547606) (lf 16040452267) (lf 16040452267)) (lf 128106595147973) (lf 15504007331)) (node (node (lf 4093911069) (lf 3211631) (lf 4093911069) (lf 4093911069)) (lf 136901614182553) (lf 14966972619) (lf 9150634525732254580904))) (node (node (node (lf 1122437) (lf 141303419363561) (lf 1122437) (lf 1122437)) (node (lf 55528357437477) (lf 17046757502) (lf 55528357437477) (lf 55528357437477)) (lf 1144019871287689374) (lf 123709622509721)) (node (node (lf 1450129) (lf 141304358904033) (lf 1450129) (lf 1450129)) (node (lf 8560118005452542083208) (lf 123157382692916) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 125907571876035) (lf 123710025162959)) (node (node (lf 17593863946260) (lf 3227943) (lf 17593863946260) (lf 17593863946260)) (node (lf 97318524526761) (lf 136354743648356) (lf 97318524526761) (lf 97318524526761)) (lf 8560262138234951729288) (lf 130307497435301)) (node (node (lf 4228128799) (lf 139269) (lf 4228128799) (lf 4228128799)) (lf 103916399648939) (lf 101553901283135817486237712) (lf 129757540335786))) (node (node (node (lf 79791760533807327459983364) (lf 1859795) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8412490009117514285188) (lf 14362484822) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691421857) (lf 9150593986187843141784)) (node (node (lf 7748434236364146507923) (lf 3219847) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3020251173) (lf 139650460008506) (lf 3020251173) (lf 3020251173)) (lf 47834058006599) (lf 9371954918370892693662)) (node (node (lf 119309428007049) (lf 3350935) (lf 119309428007049) (lf 119309428007049)) (lf 33538661720085) (lf 14698504387) (lf 128108608413863)) (node (node (lf 14966841503) (lf 14227767301) (lf 14966841503) (lf 14966841503)) (lf 33539064504365) (lf 14295916739) (lf 16175177957))) (node (node (node (lf 1679505) (lf 1040443) (lf 1679505) (lf 1679505)) (node (lf 127004935774371) (lf 98966247473176) (lf 127004935774371) (lf 127004935774371)) (lf 9445602264933595545776) (lf 53332555817037)) (node (node (lf 117108525670547) (lf 3326221) (lf 117108525670547) (lf 117108525670547)) (node (lf 15906349229) (lf 126457259802696) (lf 15906349229) (lf 15906349229)) (lf 127008023044291) (lf 141302345490593)) (node (node (lf 120407194837147) (lf 3211601) (lf 120407194837147) (lf 120407194837147)) (lf 846776247694688404) (lf 15906480325) (lf 136904835915977)) (node (node (lf 123705863954585) (lf 17046683653) (lf 123705863954585) (lf 123705863954585)) (lf 106115557138589) (lf 118761551708356) (lf 13503584177088541343790)))) (node (node (node (node (lf 1204359) (lf 62129856946257) (lf 1204359) (lf 1204359)) (node (lf 12013854883) (lf 14630838362) (lf 12013854883) (lf 12013854883)) (lf 8523341871) (lf 999917878962176198)) (node (node (lf 1695879) (lf 140754603065566) (lf 1695879) (lf 1695879)) (node (lf 128104984289447) (lf 123156577386536) (lf 128104984289447) (lf 128104984289447)) (lf 55530236715075) (lf 69825364451415)) (node (node (lf 87421443301523) (lf 3326235) (lf 87421443301523) (lf 87421443301523)) (node (lf 8781505959783715651750) (lf 125358956118106) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128107668906183) (lf 59930162274341)) (node (node (lf 6241624093) (lf 3252619) (lf 6241624093) (lf 6241624093)) (lf 1116994424494424216) (lf 16040845519) (lf 16040960203))) (node (node (node (lf 1105927) (lf 132507057856721) (lf 1105927) (lf 1105927)) (node (lf 88255274378863047984037892) (lf 11275477032) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1581121) (lf 123709622493385)) (node (node (lf 1812111379) (lf 17249018081) (lf 1812111379) (lf 1812111379)) (node (lf 1342097980676988962) (lf 136351522422836) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 117111747322053) (lf 140202833862815)) (node (node (lf 88520954929301) (lf 3244331) (lf 88520954929301) (lf 88520954929301)) (node (lf 132503030833321) (lf 139653412798566) (lf 132503030833321) (lf 132503030833321)) (lf 12175256455500821782594) (lf 1062975421309026468)) (node (node (lf 6375596055) (lf 10200743941) (lf 6375596055) (lf 6375596055)) (lf 105015911276699) (lf 132506252353743) (lf 62129722662957))) (node (node (node (lf 7379382255801213173892) (lf 2039929) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 25841275035683) (lf 15033573472) (lf 25841275035683) (lf 25841275035683)) (lf 106115691323553) (lf 6376087579)) (node (node (lf 46731190509587) (lf 3350935) (lf 46731190509587) (lf 46731190509587)) (node (lf 4094009381) (lf 119859653066816) (lf 4094009381) (lf 4094009381)) (lf 56630151012419) (lf 53332690051105)) (node (node (lf 7969822190145161576584) (lf 3342661) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 32988905898004) (lf 5436448837) (lf 1071984270166999206)) (node (node (lf 35736342749209) (lf 14630469637) (lf 35736342749209) (lf 35736342749209)) (lf 11658630518499585654812) (lf 14430134419) (lf 16175177901))) (node (node (node (lf 1417373) (lf 2097388) (lf 1417373) (lf 1417373)) (node (lf 1035920284480454790) (lf 116558433779736) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 9445602263833815416992) (lf 53332555767885)) (node (node (lf 117110136316053) (lf 3260687) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288719399) (lf 117661971955796) (lf 3288719399) (lf 3288719399)) (lf 8486466154191170060422) (lf 1153045214564909264)) (node (node (lf 102815008776339) (lf 3244381) (lf 102815008776339) (lf 102815008776339)) (lf 507926) (lf 6376005711) (lf 132506789388489)) (node (node (lf 123708011454621) (lf 1187975) (lf 123708011454621) (lf 123708011454621)) (lf 12685058221) (lf 117112082825364) (lf 16175194319)))) (node (node (node (node (lf 1597587) (lf 62129789829200) (lf 1597587) (lf 1597587)) (node (lf 8338730055520019054755) (lf 15301927012) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 106115691405471) (lf 999917878962077846)) (node (node (lf 927837191354318982) (lf 140203706269886) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 128104984289445) (lf 136350717116456) (lf 128104984289445) (lf 128104984289445)) (lf 46734412161093) (lf 69825364418591)) (node (node (lf 711652314142883974) (lf 3277089) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 62126769446959) (lf 139652607492186) (lf 62126769446959) (lf 62126769446959)) (lf 128107668906181) (lf 59380406452260)) (node (node (lf 12684861595) (lf 3219847) (lf 12684861595) (lf 12684861595)) (lf 4228358203) (lf 53331750412361) (lf 15906463915))) (node (node (node (lf 581639) (lf 141303419314385) (lf 581639) (lf 581639)) (node (lf 99517413499043) (lf 12483436602) (lf 99517413499043) (lf 99517413499043)) (lf 35738221944865) (lf 119311307448473)) (node (node (lf 10403094675) (lf 17248821441) (lf 10403094675) (lf 10403094675)) (node (lf 12550774955) (lf 116560715481146) (lf 12550774955) (lf 12550774955)) (lf 7822338331541218279556) (lf 140202699612367)) (node (node (lf 119307817394327) (lf 3244337) (lf 119307817394327) (lf 119307817394327)) (lf 8855301943827497320592) (lf 113813212455107) (lf 7382818886)) (node (node (lf 10805829783) (lf 12080021509) (lf 10805829783) (lf 10805829783)) (lf 855787295844221082) (lf 132506252353737) (lf 1974509))) (node (node (node (lf 630801) (lf 136904835801273) (lf 630801) (lf 630801)) (node (lf 56628003282983) (lf 15436226662) (lf 56628003282983) (lf 56628003282983)) (lf 141300197728441) (lf 122610245001371)) (node (node (lf 46732801155093) (lf 3260681) (lf 46732801155093) (lf 46732801155093)) (node (lf 11611234469) (lf 131954281152576) (lf 11611234469) (lf 11611234469)) (lf 98531217785703672605851654) (lf 53332622934048)) (node (node (lf 32437539397651) (lf 3260743) (lf 32437539397651) (lf 32437539397651)) (lf 103915996995749) (lf 7315497029) (lf 1071983720075411622)) (node (node (lf 53328528777241) (lf 15301640197) (lf 53328528777241) (lf 53328528777241)) (lf 106115557187741) (lf 1744981) (lf 69826572574823))) (node (node (node (lf 253969) (lf 1933500) (lf 253969) (lf 253969)) (node (lf 26940786663461) (lf 125354526933016) (lf 26940786663461) (lf 26940786663461)) (lf 40686628405315) (lf 12839352759550854397980)) (node (node (lf 7822230220957683957892) (lf 3195157) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7449468967) (lf 126458065109076) (lf 7449468967) (lf 7449468967)) (lf 44535120453641) (lf 9445746397715736690848)) (node (node (lf 837756402579759250) (lf 3211615) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115288703129) (lf 6375989319) (lf 128108474212521)) (node (node (lf 8265006124671624773776) (lf 12080021511) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 4362592315) (lf 6308945990) (lf 132507192058031))))) (node (node (node (node (node (lf 286739) (lf 16040911023) (lf 286739) (lf 286739)) (node (lf 2885984291) (lf 12886007872) (lf 2885984291) (lf 2885984291)) (lf 4362592287) (lf 119311441748167)) (node (node (lf 647215) (lf 8523604031) (lf 647215) (lf 647215)) (node (lf 22542538801160) (lf 98967321215016) (lf 22542538801160) (lf 22542538801160)) (lf 13624729795) (lf 53332690034719)) (node (node (lf 47830836387863) (lf 3211543) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040468655) (lf 123159664394326) (lf 16040468655) (lf 16040468655)) (lf 43985364631560) (lf 15369789603)) (node (node (lf 2214830107) (lf 3309933) (lf 2214830107) (lf 2214830107)) (lf 106115288604825) (lf 14966989007) (lf 9150666052579048063176))) (node (node (node (lf 172037) (lf 62129655382064) (lf 172037) (lf 172037)) (node (lf 55528357404707) (lf 16643981319) (lf 55528357404707) (lf 55528357404707)) (lf 140200551866527) (lf 119311441764505)) (node (node (lf 663569) (lf 141304358969585) (lf 663569) (lf 663569)) (node (lf 6789194545579406164104) (lf 116560312827956) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 97926681079912863791333380) (lf 123710025195727)) (node (node (lf 13745439023113) (lf 3309861) (lf 13745439023113) (lf 13745439023113)) (node (lf 91880723694654925561987088) (lf 139653010145376) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 8560262142083443769540) (lf 130307766132933)) (node (node (lf 1302559) (lf 1105925) (lf 1302559) (lf 1302559)) (lf 105016045559987) (lf 62128917192781) (lf 130857723248842))) (node (node (node (lf 1122313) (lf 9445818464107209818288) (lf 1122313) (lf 1122313)) (node (lf 125906229469349) (lf 14227767313) (lf 125906229469349) (lf 125906229469349)) (lf 35738154827808) (lf 136903761928345)) (node (node (lf 14161207443) (lf 3162371) (lf 14161207443) (lf 14161207443)) (node (lf 837765199746654370) (lf 126456320278586) (lf 837765199746654370) (lf 837765199746654370)) (lf 1630279) (lf 8265145767599913156766)) (node (node (lf 101715094446217) (lf 3277117) (lf 101715094446217) (lf 101715094446217)) (lf 12550824083) (lf 14698520779) (lf 128108608643271)) (node (node (lf 14966579355) (lf 12885991488) (lf 14966579355) (lf 14966579355)) (lf 35738222026805) (lf 8855446076609772716176) (lf 15906676909))) (node (node (node (lf 9887797121271134814212) (lf 1153058409375531192) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 6912598055) (lf 17046683665) (lf 6912598055) (lf 6912598055)) (lf 141300197695649) (lf 120410617757850)) (node (node (lf 99516071190675) (lf 3244301) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906250925) (lf 119860189937736) (lf 15906250925) (lf 15906250925)) (lf 118211393167559) (lf 123710025179297)) (node (node (lf 10404369013426501156891) (lf 3293515) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 846777897163571364) (lf 15906480331) (lf 136905372803303)) (node (node (lf 106113677910173) (lf 16107217008) (lf 106113677910173) (lf 106113677910173)) (lf 12685107373) (lf 50583239688212) (lf 69826438291535)))) (node (node (node (node (lf 1204357) (lf 140203773452463) (lf 1204357) (lf 1204357)) (node (lf 12013838499) (lf 14228185172) (lf 12013838499) (lf 12013838499)) (lf 4228341807) (lf 122609976631495)) (node (node (lf 1695889) (lf 141304358887615) (lf 1695889) (lf 1695889)) (node (lf 101716168335525) (lf 116559507521576) (lf 101716168335525) (lf 101716168335525)) (lf 8338874188302428700867) (lf 69825498701903)) (node (node (lf 5838659603) (lf 3195163) (lf 5838659603) (lf 5838659603)) (node (lf 12819226791) (lf 136353804124246) (lf 12819226791) (lf 12819226791)) (lf 110514274869385) (lf 1859779)) (node (node (lf 6241394717) (lf 3285391) (lf 6241394717) (lf 6241394717)) (lf 864792845361676440) (lf 16040714443) (lf 9150666052579047833768))) (node (node (node (lf 1220741) (lf 132507192074449) (lf 1220741) (lf 1220741)) (node (lf 55528894308389) (lf 10200743953) (lf 55528894308389) (lf 55528894308389)) (lf 9371810785588751483038) (lf 136903762043081)) (node (node (lf 1712273) (lf 141304358904001) (lf 1712273) (lf 1712273)) (node (lf 8560118009301034123400) (lf 125356405981236) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 117111747289283) (lf 140202833862871)) (node (node (lf 13745371906056) (lf 3309863) (lf 13745371906056) (lf 13745371906056)) (node (lf 106114751783081) (lf 139653278580836) (lf 106114751783081) (lf 106114751783081)) (lf 8560262142083443769480) (lf 1062977070778040516)) (node (node (lf 6375612447) (lf 1187845) (lf 6375612447) (lf 6375612447)) (lf 103916399648923) (lf 101553901350691461298487312) (lf 130857051963562))) (node (node (node (lf 79791760605864921497911300) (lf 1859763) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8412526040113556504708) (lf 14630469649) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 141300197744829) (lf 9150593986187708924056)) (node (node (lf 1220629) (lf 3227907) (lf 1220629) (lf 1220629)) (node (lf 3288703013) (lf 109964048269376) (lf 3288703013) (lf 3288703013)) (lf 56630151028807) (lf 9371950412022486253726)) (node (node (lf 6789122479188201341064) (lf 3178821) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 4026966052) (lf 981897982156300482) (lf 127008828350631)) (node (node (lf 8191210140627843104918) (lf 14228168788) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064504349) (lf 14295916691) (lf 132507057823949))) (node (node (node (lf 1286277) (lf 745531) (lf 1286277) (lf 1286277)) (node (lf 127005338443943) (lf 102264782405656) (lf 127005338443943) (lf 127005338443943)) (lf 9445602264933595545760) (lf 53332555816989)) (node (node (lf 117110136283283) (lf 3162383) (lf 117110136283283) (lf 117110136283283)) (node (lf 8707709976289488486564) (lf 131954818023496) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 127008023109831) (lf 141302345441489)) (node (node (lf 102814874558611) (lf 3260753) (lf 102814874558611) (lf 102814874558611)) (lf 846777897163456660) (lf 1062963875027697860) (lf 136904835915945)) (node (node (lf 123708011454623) (lf 17046741118) (lf 123708011454623) (lf 123708011454623)) (lf 12953559221) (lf 972894631594852500) (lf 13503584176538181550126)))) (node (node (node (node (lf 1335431) (lf 62129856946225) (lf 1335431) (lf 1335431)) (node (lf 15235080355) (lf 15033171975) (lf 15235080355) (lf 15235080355)) (lf 8523341855) (lf 8191327264458147414166)) (node (node (lf 1433759) (lf 140754603065534) (lf 1433759) (lf 1433759)) (node (lf 101716168335497) (lf 125355600674856) (lf 101716168335497) (lf 101716168335497)) (lf 46734412128323) (lf 52232909938719)) (node (node (lf 118207768879251) (lf 3178785) (lf 118207768879251) (lf 118207768879251)) (node (lf 1450033) (lf 126458467762266) (lf 1450033) (lf 1450033)) (lf 119310502125705) (lf 7248584772)) (node (node (lf 3394471143134332141588) (lf 3162491) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 1116998273120665752) (lf 8781650092566125297862) (lf 16040960171))) (node (node (node (lf 73735) (lf 132507057856689) (lf 73735) (lf 73735)) (node (lf 95119098552483) (lf 12080021521) (lf 95119098552483) (lf 95119098552483)) (lf 35738356260913) (lf 136904298930389)) (node (node (lf 1812127763) (lf 17249018049) (lf 1812127763) (lf 1812127763)) (node (lf 1342104577880981547) (lf 139650057355316) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 125907840344261) (lf 122610245099727)) (node (node (lf 101715094462613) (lf 3309867) (lf 101715094462613) (lf 101715094462613)) (node (lf 132504104607913) (lf 136355548954736) (lf 132504104607913) (lf 132504104607913)) (lf 1486230763086635074) (lf 1062977070777794724)) (node (node (lf 6375858207) (lf 10201636888) (lf 6375858207) (lf 6375858207)) (lf 105015911211163) (lf 123709085556937) (lf 1639371844329504812))) (node (node (node (lf 7379454313395251101828) (lf 141303956185305) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 2751782947) (lf 15301640209) (lf 2751782947) (lf 2751782947)) (lf 141300197744817) (lf 423388948615217178)) (node (node (lf 46732801122323) (lf 3178761) (lf 46732801122323) (lf 46732801122323)) (node (lf 7315234853) (lf 123158187999296) (lf 7315234853) (lf 7315234853)) (lf 56630687883331) (lf 53332689952801)) (node (node (lf 7969822190145161560200) (lf 3162439) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103916265447603) (lf 6241787981) (lf 8781695141208057757862)) (node (node (lf 53328528793625) (lf 14630821978) (lf 53328528793625) (lf 53328528793625)) (lf 11658617006051033448476) (lf 14698569923) (lf 15906676941))) (node (node (node (lf 1679517) (lf 17181802684) (lf 1679517) (lf 1679517)) (node (lf 1035923583082487942) (lf 117657945423896) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 1597507) (lf 53332555767837)) (node (node (lf 117110136348821) (lf 3293455) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228259887) (lf 119860995244116) (lf 4228259887) (lf 4228259887)) (lf 8486466157489704943750) (lf 1013431976446263456)) (node (node (lf 120407194820755) (lf 3277149) (lf 120407194820755) (lf 120407194820755)) (lf 311318) (lf 7449747535) (lf 132506789388457)) (node (node (lf 123708011454617) (lf 10201653272) (lf 123708011454617) (lf 123708011454617)) (lf 12685058205) (lf 118761551593620) (lf 16175194287)))) (node (node (node (node (lf 1597603) (lf 62129789829168) (lf 1597603) (lf 1597603)) (node (lf 1351717) (lf 15435874311) (lf 1351717) (lf 1351717)) (lf 140200686117051) (lf 999917328870719638)) (node (node (lf 1187857) (lf 17249067257) (lf 1187857) (lf 1187857)) (node (lf 101716168319113) (lf 139649252048936) (lf 101716168319113) (lf 101716168319113)) (lf 55530505183301) (lf 105784551419033653416149022)) (node (node (lf 963857191877664902) (lf 3293473) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 35737416605737) (lf 125359358771296) (lf 35737416605737) (lf 35737416605737)) (lf 119310502109321) (lf 59380406452260)) (node (node (lf 10805813397) (lf 3277179) (lf 10805813397) (lf 10805813397)) (lf 4094124075) (lf 62127843434569) (lf 16040878283))) (node (node (node (lf 1122439) (lf 141303419314353) (lf 1122439) (lf 1122439)) (node (lf 125905692565667) (lf 12885426193) (lf 125905692565667) (lf 125905692565667)) (lf 35738289143856) (lf 136903762026649)) (node (node (lf 12013707411) (lf 141303956250849) (lf 12013707411) (lf 12013707411)) (node (lf 102816082649251) (lf 117660227125306) (lf 102816082649251) (lf 102816082649251)) (lf 8412634141899923931268) (lf 140202699612319)) (node (node (lf 101715094462601) (lf 3260721) (lf 101715094462601) (lf 101715094462601)) (lf 12550840499) (lf 120410416455883) (lf 7382818854)) (node (node (lf 12819112095) (lf 12080685108) (lf 12819112095) (lf 12819112095)) (lf 855787295844155546) (lf 8265082710607389065360) (lf 16175177933))) (node (node (node (lf 368645) (lf 140754200363224) (lf 368645) (lf 368645)) (node (lf 6912548903) (lf 16107044881) (lf 6912548903) (lf 6912548903)) (lf 106115557105825) (lf 120410684874907)) (node (node (lf 46732801187861) (lf 3293449) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992683) (lf 136352327729216) (lf 12684992683) (lf 12684992683)) (lf 98531217821735768159698950) (lf 436900847076114464)) (node (node (lf 50029725442067) (lf 3342663) (lf 50029725442067) (lf 50029725442067)) (lf 103915996995733) (lf 7315628109) (lf 132506789404901)) (node (node (lf 53330676293661) (lf 15301910628) (lf 53330676293661) (lf 53330676293661)) (lf 12953559227) (lf 51132995510293) (lf 62129856897103))) (node (node (node (lf 385041) (lf 17181802684) (lf 385041) (lf 385041)) (node (lf 22542605918217) (lf 126454038577176) (lf 22542605918217) (lf 22542605918217)) (lf 13356277955) (lf 1826911)) (node (node (lf 1237015) (lf 3227925) (lf 1237015) (lf 1237015)) (node (lf 7449600047) (lf 131955623329876) (lf 7449600047) (lf 7449600047)) (lf 44535120437257) (lf 1153045214162190496)) (node (node (lf 981871590655615122) (lf 3318163) (lf 981871590655615122) (lf 981871590655615122)) (lf 136902151184565) (lf 7449731143) (lf 136905372803273)) (node (node (lf 8265006124671624741008) (lf 12080701492) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 35738356244527) (lf 6308945942) (lf 140203907735759))))) (node (node (node (node (node (lf 548883) (lf 17114718415) (lf 548883) (lf 548883)) (node (lf 23092294615075) (lf 13422362631) (lf 23092294615075) (lf 23092294615075)) (lf 8523358271) (lf 122610110881991)) (node (node (lf 9961593105864873607174) (lf 69826438225983) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 26391030841352) (lf 102265856147496) (lf 26391030841352) (lf 26391030841352)) (lf 14161600707) (lf 53332690001999)) (node (node (lf 5838675991) (lf 3227927) (lf 5838675991) (lf 5838675991)) (node (lf 11745452199) (lf 125358687682646) (lf 11745452199) (lf 11745452199)) (lf 43985364615176) (lf 1892579)) (node (node (lf 1946378261) (lf 3342701) (lf 1946378261) (lf 1946378261)) (lf 136902151184553) (lf 16040730831) (lf 9150666052579048063144))) (node (node (node (lf 303109) (lf 132507192107241) (lf 303109) (lf 303109)) (node (lf 55528894275619) (lf 16644104312) (lf 55528894275619) (lf 55528894275619)) (lf 864796144299262110) (lf 123709622509769)) (node (node (lf 1187977) (lf 141304358969569) (lf 1187977) (lf 1187977)) (node (lf 8560118009301034123428) (lf 117659824472116) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 112713432342723) (lf 140202833862875)) (node (node (lf 18143619768329) (lf 3162407) (lf 18143619768329) (lf 18143619768329)) (node (lf 91882494582086001678942224) (lf 126459138850916) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 7969930299079227113608) (lf 130307766132901)) (node (node (lf 2214846491) (lf 1089543) (lf 2214846491) (lf 2214846491)) (lf 105016045559979) (lf 62128917192777) (lf 130857723248810))) (node (node (node (lf 40134926082057) (lf 9445818464106941382832) (lf 40134926082057) (lf 40134926082057)) (node (lf 125906229502117) (lf 14228267092) (lf 125906229502117) (lf 125906229502117)) (lf 106115691421881) (lf 9150593986187843240136)) (node (node (lf 12013756563) (lf 3187075) (lf 12013756563) (lf 12013756563)) (node (lf 1417261) (lf 131953878499386) (lf 1417261) (lf 1417261)) (lf 47833655337027) (lf 9371954918371161194654)) (node (node (lf 119307280490633) (lf 3309885) (lf 119307280490633) (lf 119307280490633)) (lf 837768498751226002) (lf 13893198019) (lf 131407277777095)) (node (node (lf 12819095703) (lf 13422362629) (lf 12819095703) (lf 12819095703)) (lf 35738222026797) (lf 14430150867) (lf 1941709))) (node (node (node (lf 1286289) (lf 1153058409375531192) (lf 1286289) (lf 1286289)) (node (lf 88859811084653856798556166) (lf 17046839422) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 141300197630113) (lf 999919527894007962)) (node (node (lf 117108257235091) (lf 3260685) (lf 117108257235091) (lf 117108257235091)) (node (lf 12684992677) (lf 123158724870216) (lf 12684992677) (lf 12684992677)) (lf 127007486189767) (lf 141302345490641)) (node (node (lf 87421711769747) (lf 3342667) (lf 87421711769747) (lf 87421711769747)) (lf 846777897163571348) (lf 14027432133) (lf 132506789404873)) (node (node (lf 123705863954589) (lf 16643981317) (lf 123705863954589) (lf 123705863954589)) (lf 12685107357) (lf 117112149942421) (lf 69826438291503)))) (node (node (node (node (lf 1335429) (lf 9372026984762097385646) (lf 1335429) (lf 1335429)) (node (lf 15235063971) (lf 14362001415) (lf 15235063971) (lf 15235063971)) (lf 4228341791) (lf 118211661586583)) (node (node (lf 1302663) (lf 141304358756543) (lf 1302663) (lf 1302663)) (node (lf 128104447402149) (lf 117659019165736) (lf 128104447402149) (lf 128104447402149)) (lf 1613893) (lf 69825498701855)) (node (node (lf 5838725143) (lf 3244315) (lf 5838725143) (lf 5838725143)) (node (lf 16040452263) (lf 139652339056726) (lf 16040452263) (lf 16040452263)) (lf 119311039013063) (lf 1859747)) (node (node (lf 4093878293) (lf 3309935) (lf 4093878293) (lf 4093878293)) (lf 1116998273120764072) (lf 14966972615) (lf 9150666052578913616040))) (node (node (node (lf 1351813) (lf 141303419363505) (lf 1351813) (lf 1351813)) (node (lf 55528894341157) (lf 10201735192) (lf 55528894341157) (lf 55528894341157)) (lf 1144019871287591070) (lf 119311441666201)) (node (node (lf 1204243) (lf 141304358772929) (lf 1204243) (lf 1204243)) (node (lf 8560118009301034107016) (lf 126455917625396) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 125907840311491) (lf 123710025162911)) (node (node (lf 17593863946248) (lf 3162411) (lf 17593863946248) (lf 17593863946248)) (node (lf 132503030849705) (lf 131956831289446) (lf 132503030849705) (lf 132503030849705)) (lf 8560262142083443753096) (lf 1062977070778040484)) (node (node (lf 2080595991) (lf 1089553) (lf 2080595991) (lf 2080595991)) (lf 103916399583387) (lf 114912858317001) (lf 1941613))) (node (node (node (lf 110512261243017) (lf 1728691) (lf 110512261243017) (lf 110512261243017)) (node (lf 8412526040113757855876) (lf 14630920282) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115691389089) (lf 1794139)) (node (node (lf 29138736029715) (lf 3260675) (lf 29138736029715) (lf 29138736029715)) (node (lf 4094042157) (lf 116561118134336) (lf 4094042157) (lf 4094042157)) (lf 56630687899719) (lf 1843297)) (node (node (lf 7969714099905612644488) (lf 3195205) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4026966036) (lf 1679437) (lf 131407143297191)) (node (node (lf 1318945) (lf 14362001413) (lf 1318945) (lf 1318945)) (lf 35738221977645) (lf 14698602707) (lf 132507057823917))) (node (node (node (lf 1417349) (lf 207816154103866) (lf 1417349) (lf 1417349)) (node (lf 127005338427555) (lf 105563317338136) (lf 127005338427555) (lf 127005338427555)) (lf 9445602264933595480224) (lf 51133398294605)) (node (node (lf 99516339658901) (lf 3211535) (lf 99516339658901) (lf 99516339658901)) (node (lf 1433647) (lf 136352864600136) (lf 1433647) (lf 1433647)) (lf 7896134315035445444742) (lf 141302345441441)) (node (node (lf 120407060603027) (lf 3342673) (lf 120407060603027) (lf 120407060603027)) (lf 4228177943) (lf 1695823) (lf 128108608430249)) (node (node (lf 106113677893785) (lf 1187847) (lf 106113677893785) (lf 106113677893785)) (lf 12953559213) (lf 118761551708308) (lf 16175194343)))) (node (node (node (node (lf 1597575) (lf 62129856716849) (lf 1597575) (lf 1597575)) (node (lf 12013887651) (lf 15033491552) (lf 12013887651) (lf 12013887651)) (lf 96114251527134608856825886) (lf 999917878962176150)) (node (node (lf 1695903) (lf 140754602934462) (lf 1695903) (lf 1695903)) (node (lf 128105521160359) (lf 126455112319016) (lf 128105521160359) (lf 128105521160359)) (lf 55530505150531) (lf 69825364451407)) (node (node (lf 118208171548823) (lf 3211553) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737416622121) (lf 131956025983066) (lf 35737416622121) (lf 35737416622121)) (lf 128106595147913) (lf 7248584740)) (node (node (lf 10805813403) (lf 3187075) (lf 10805813403) (lf 10805813403)) (lf 1531963) (lf 1712209) (lf 15906660555))) (node (node (node (lf 188423) (lf 141303419347153) (lf 188423) (lf 188423)) (node (lf 99517145063587) (lf 12080783412) (lf 99517145063587) (lf 99517145063587)) (lf 35738356260897) (lf 123709622493337)) (node (node (lf 14295127719955) (lf 17248952545) (lf 14295127719955) (lf 14295127719955)) (node (lf 11745468587) (lf 105565599039546) (lf 11745468587) (lf 11745468587)) (lf 125908377215173) (lf 140202699612375)) (node (node (lf 119307280507029) (lf 3178801) (lf 119307280507029) (lf 119307280507029)) (node (lf 7084346957107568115856) (lf 139654083887216) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1486237360290627659) (lf 1892455)) (node (node (lf 3468267126628559306774) (lf 11274616837) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 102816351084699) (lf 132505178579145) (lf 1639370194458083372))) (node (node (node (lf 237585) (lf 141303956185273) (lf 237585) (lf 237585)) (node (lf 56627600613411) (lf 15302008932) (lf 56627600613411) (lf 56627600613411)) (lf 141300197744801) (lf 122610245066955)) (node (node (lf 29139004497941) (lf 3211529) (lf 29139004497941) (lf 29139004497941)) (node (lf 7315365933) (lf 125357211287616) (lf 7315365933) (lf 7315365933)) (lf 56630687948871) (lf 53332555735073)) (node (node (lf 1269787) (lf 3211591) (lf 1269787) (lf 1269787)) (lf 101716973740197) (lf 7315529805) (lf 1044962122311188646)) (node (node (lf 53330676293663) (lf 15033171973) (lf 53330676293663) (lf 53330676293663)) (lf 106115557187765) (lf 14698569875) (lf 15906676909))) (node (node (node (lf 1679533) (lf 2097340) (lf 1679533) (lf 1679533)) (node (lf 1035923583015338118) (lf 119856968712216) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 4765294659) (lf 12839366271999406669852)) (node (node (lf 6641530511650192507012) (lf 3326223) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449485359) (lf 123159530176596) (lf 7449485359) (lf 7449485359)) (lf 1646665) (lf 1153045214564909216)) (node (node (lf 120409073901723) (lf 3342685) (lf 120409073901723) (lf 120409073901723)) (lf 4161060886) (lf 5302214727) (lf 136904835899593)) (node (node (lf 7084274890716363292816) (lf 11274616839) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 7084401006900703232156) (lf 1761367) (lf 140203907735783)))) (node (node (node (node (lf 873787397950718084) (lf 508967238280806448) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 29139809902627) (lf 15436144742) (lf 29139809902627) (lf 29139809902627)) (lf 140200686117039) (lf 123709622509781)) (node (node (lf 139273) (lf 17249067249) (lf 139273) (lf 139273)) (node (lf 128105521160357) (lf 102266661453876) (lf 128105521160357) (lf 128105521160357)) (lf 55531042054213) (lf 105785658228184424664121374)) (node (node (lf 963857191810515078) (lf 3178789) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 62125695672361) (lf 126458870415456) (lf 62125695672361) (lf 62125695672361)) (lf 128106595131529) (lf 130307766132963)) (node (node (lf 12684894365) (lf 3309947) (lf 12684894365) (lf 12684894365)) (lf 4228341803) (lf 62128917192783) (lf 16040878251))) (node (node (node (lf 1237127) (lf 9445818464107210014928) (lf 1237127) (lf 1237127)) (node (lf 125906229436579) (lf 12886089792) (lf 125906229436579) (lf 125906229436579)) (lf 35738289143840) (lf 136904298930377)) (node (node (lf 14161191059) (lf 141303956119745) (lf 14161191059) (lf 14161191059)) (node (lf 11745452195) (lf 119859250413626) (lf 11745452195) (lf 11745452195)) (lf 8412670170696942895236) (lf 140202699579599)) (node (node (lf 88520954912905) (lf 3309873) (lf 88520954912905) (lf 88520954912905)) (lf 12148170915) (lf 13893214411) (lf 6912786470)) (node (node (lf 14966595743) (lf 12482723845) (lf 14966595743) (lf 14966595743)) (lf 846779546229620890) (lf 8855378520966094717072) (lf 16175177901))) (node (node (node (lf 368669) (lf 140754200363192) (lf 368669) (lf 368669)) (node (lf 3154436131) (lf 16107315312) (lf 3154436131) (lf 3154436131)) (lf 141300197728433) (lf 122060489244874)) (node (node (lf 83417800140907063963435012) (lf 3326217) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15906218155) (lf 139650862661696) (lf 15906218155) (lf 15906218155)) (lf 113812943986883) (lf 53332622835744)) (node (node (lf 32437673615379) (lf 3162443) (lf 32437673615379) (lf 32437673615379)) (lf 99517816152213) (lf 3984911095072614334532) (lf 136904835916005)) (node (node (lf 53330676293657) (lf 15435874309) (lf 53330676293657) (lf 53330676293657)) (lf 103916399665325) (lf 6174711876) (lf 62129856897071))) (node (node (node (lf 647185) (lf 2089087) (lf 647185) (lf 647185)) (node (lf 26940786663433) (lf 131951596797976) (lf 26940786663433) (lf 26940786663433)) (lf 13624713411) (lf 53332690034775)) (node (node (lf 1677910035) (lf 3277077) (lf 1677910035) (lf 1677910035)) (node (lf 11879702699) (lf 136353669906516) (lf 11879702699) (lf 11879702699)) (lf 43985364631620) (lf 15504023779)) (node (node (lf 981886983818403986) (lf 3342687) (lf 981886983818403986) (lf 981886983818403986)) (lf 101716973658265) (lf 7449862223) (lf 136905372803241)) (node (node (lf 8265006124671490523280) (lf 12482723847) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 35738356244511) (lf 5839044630) (lf 140203907735727))))) (node (node (node (node (node (lf 548899) (lf 17114718383) (lf 548899) (lf 548899)) (node (lf 11208532131) (lf 13422878792) (lf 11208532131) (lf 11208532131)) (lf 69823350956079) (lf 122610110881943)) (node (node (lf 1302673) (lf 69826371108926) (lf 1302673) (lf 1302673)) (node (lf 26391030824968) (lf 105564391079976) (lf 26391030824968) (lf 26391030824968)) (lf 15235342531) (lf 69825498701911)) (node (node (lf 2080563219) (lf 3277079) (lf 2080563219) (lf 2080563219)) (node (lf 12819226795) (lf 126458199326806) (lf 12819226795) (lf 12819226795)) (lf 119310502125765) (lf 15504007363)) (node (node (lf 2214830101) (lf 3162479) (lf 2214830101) (lf 2214830101)) (lf 136902151184537) (lf 13893198023) (lf 8855486620552901755048))) (node (node (node (lf 565253) (lf 132507192107185) (lf 565253) (lf 565253)) (node (lf 29140078370853) (lf 17046683655) (lf 29140078370853) (lf 29140078370853)) (lf 1144019871287689390) (lf 136904298930391)) (node (node (lf 1319057) (lf 141304358969537) (lf 1319057) (lf 1319057)) (node (lf 8560081976655523119240) (lf 119858847760436) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 117111478853827) (lf 123710025195679)) (node (node (lf 18143619751945) (lf 3211559) (lf 18143619751945) (lf 18143619751945)) (node (lf 91882494649641645491191824) (lf 131956697071716) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 8560226109437932765320) (lf 128108474179749)) (node (node (lf 2214846487) (lf 1106053) (lf 2214846487) (lf 2214846487)) (lf 105016045559963) (lf 101553310987325458780586000) (lf 130857723052202))) (node (node (node (lf 79790579942186610048679940) (lf 9445818463007429755056) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 6641602578041397330052) (lf 14362001425) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691421873) (lf 9150593986187843240088)) (node (node (lf 14161240211) (lf 3195139) (lf 14161240211) (lf 14161240211)) (node (lf 3288703019) (lf 136351925076026) (lf 3288703019) (lf 3288703019)) (lf 56629748359235) (lf 9371954918371161129118)) (node (node (lf 119309428007061) (lf 3277119) (lf 119309428007061) (lf 119309428007061)) (lf 1482805) (lf 14698537163) (lf 131407277777063)) (node (node (lf 14966579351) (lf 13422862408) (lf 14966579351) (lf 14966579351)) (lf 35738222026781) (lf 14698586323) (lf 1941677))) (node (node (node (lf 1417361) (lf 1040475) (lf 1417361) (lf 1417361)) (node (lf 96218610196643) (lf 92369177608216) (lf 96218610196643) (lf 96218610196643)) (lf 7121298999747529801888) (lf 53332555817045)) (node (node (lf 99516339626131) (lf 3293453) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906218149) (lf 125357748158536) (lf 15906218149) (lf 15906218149)) (lf 127008023060679) (lf 123710025113761)) (node (node (lf 102815008792731) (lf 3178833) (lf 102815008792731) (lf 102815008792731)) (lf 828761849185206420) (lf 15906513101) (lf 132506789404841)) (node (node (lf 106113677910169) (lf 16644087928) (lf 106113677910169) (lf 106113677910169)) (lf 106115557138605) (lf 119311307415701) (lf 13503521126143398363182)))) (node (node (node (node (lf 1597573) (lf 1974385) (lf 1597573) (lf 1597573)) (node (lf 11476983971) (lf 14362402902) (lf 11476983971) (lf 11476983971)) (lf 8523341883) (lf 122609976533143)) (node (node (lf 1433735) (lf 140203773386943) (lf 1433735) (lf 1433735)) (node (lf 97318121824393) (lf 119858042454056) (lf 97318121824393) (lf 97318121824393)) (lf 46734143692867) (lf 52232909938767)) (node (node (lf 84023517438318590189256710) (lf 3277083) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16040583343) (lf 123159932829786) (lf 16040583343) (lf 16040583343)) (lf 128107132035271) (lf 1876069)) (node (node (lf 6241361941) (lf 3342703) (lf 6241361941) (lf 6241361941)) (lf 1116998273120764056) (lf 16040714439) (lf 16040960227))) (node (node (node (lf 1613957) (lf 141303419347177) (lf 1613957) (lf 1613957)) (node (lf 88253503491431971867082756) (lf 11274616849) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1144019321196232862) (lf 136903762043033)) (node (node (lf 1543675923) (lf 17249018097) (lf 1543675923) (lf 1543675923)) (node (lf 1400875) (lf 131953475846196) (lf 1400875) (lf 1400875)) (lf 125908377182403) (lf 140202833862863)) (node (node (lf 17593863929864) (lf 3195179) (lf 17593863929864) (lf 17593863929864)) (node (lf 106114751766697) (lf 136354877866086) (lf 106114751766697) (lf 106114751766697)) (lf 1663051) (lf 1044961022799544484)) (node (node (lf 4228112407) (lf 1187973) (lf 4228112407) (lf 4228112407)) (lf 105015911276715) (lf 123709085573321) (lf 62129722662989))) (node (node (node (lf 6198790635083801870468) (lf 15168323762) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1368103) (lf 15033171985) (lf 1368103) (lf 1368103)) (lf 141300197744825) (lf 6376104027)) (node (node (lf 46730922074131) (lf 3326211) (lf 46730922074131) (lf 46730922074131)) (node (lf 7315267629) (lf 117660629778496) (lf 7315267629) (lf 7315267629)) (lf 47834057990211) (lf 53332690051153)) (node (node (lf 7969822186296669536392) (lf 3227973) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3557064724) (lf 5167996997) (lf 1071984270166999238)) (node (node (lf 53328528793629) (lf 14362386518) (lf 53328528793629) (lf 53328528793629)) (lf 35738221977629) (lf 14430134467) (lf 16175177933))) (node (node (node (lf 1679493) (lf 17248919741) (lf 1679493) (lf 1679493)) (node (lf 783718705347707014) (lf 109961363914776) (lf 783718705347707014) (lf 783718705347707014)) (lf 9445602264933327044768) (lf 51133398294557)) (node (node (lf 117108525703317) (lf 3244303) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288719403) (lf 139651399532616) (lf 3288719403) (lf 3288719403)) (lf 8486430125394151096454) (lf 141302345375905)) (node (node (lf 120409073885339) (lf 3195229) (lf 120409073885339) (lf 120409073885339)) (lf 507942) (lf 5436465223) (lf 136905372803301)) (node (node (lf 123705863938201) (lf 1105937) (lf 123705863938201) (lf 123705863938201)) (lf 12953559197) (lf 972894631594852500) (lf 17114734831)))) (node (node (node (node (lf 1335443) (lf 62129722499121) (lf 1335443) (lf 1335443)) (node (lf 15235113123) (lf 15301640199) (lf 15235113123) (lf 15235113123)) (lf 106115691405487) (lf 972895731106496662)) (node (node (lf 1695919) (lf 1153061708313116862) (lf 1695919) (lf 1695919)) (node (lf 97318121808009) (lf 131952670539816) (lf 97318121808009) (lf 97318121808009)) (lf 55531042021443) (lf 69825364418639)) (node (node (lf 118208171532435) (lf 3244321) (lf 118208171532435) (lf 118208171532435)) (node (lf 62125695688745) (lf 136354072559706) (lf 62125695688745) (lf 62125695688745)) (lf 128107132035269) (lf 6778552356)) (node (node (lf 10537361557) (lf 3195259) (lf 10537361557) (lf 10537361557)) (lf 34638710399003) (lf 53331750412365) (lf 15906660523))) (node (node (node (lf 319495) (lf 141303419347121) (lf 319495) (lf 319495)) (node (lf 125905424130211) (lf 12482723857) (lf 125905424130211) (lf 125905424130211)) (lf 35738356162593) (lf 136903762026697)) (node (node (lf 10134659219) (lf 17248952513) (lf 10134659219) (lf 10134659219)) (node (lf 11611234467) (lf 109963645616186) (lf 11611234467) (lf 11611234467)) (lf 125908377247941) (lf 122610245099679)) (node (node (lf 101715631349911) (lf 3211569) (lf 101715631349911) (lf 101715631349911)) (node (lf 8855234388183685070992) (lf 139654620758136) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1486237360290619458) (lf 61029808136231)) (node (node (lf 10805829787) (lf 11275378728) (lf 10805829787) (lf 10805829787)) (lf 855787295844221098) (lf 132506252353741) (lf 16175177957))) (node (node (node (lf 368657) (lf 141303956054201) (lf 368657) (lf 368657)) (node (lf 3154452519) (lf 15435874321) (lf 3154452519) (lf 3154452519)) (lf 106115557171361) (lf 122610245066907)) (node (node (lf 46731190542357) (lf 3227913) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879686315) (lf 126456722931776) (lf 11879686315) (lf 11879686315)) (lf 98530627489893313900199942) (lf 53332622934096)) (node (node (lf 32437673631771) (lf 3227975) (lf 32437673631771) (lf 32437673631771)) (lf 101716973740181) (lf 6241755205) (lf 1071984270166769830)) (node (node (lf 35736342732825) (lf 15033475168) (lf 35736342732825) (lf 35736342732825)) (lf 106115557187757) (lf 8043744303020015894674) (lf 1957999))) (node (node (node (lf 918828892453732484) (lf 17181802684) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1384489) (lf 123155503644696) (lf 1384489) (lf 1384489)) (lf 5033730115) (lf 12839366271999406604316)) (node (node (lf 7822122132367603810436) (lf 3178773) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4228243495) (lf 125358553464916) (lf 4228243495) (lf 4228243495)) (lf 40136939708425) (lf 1153045214564843680)) (node (node (lf 120409073868947) (lf 3162463) (lf 120409073868947) (lf 120409073868947)) (lf 106115288703145) (lf 6375989323) (lf 136904835899561)) (node (node (lf 8264866511433774596240) (lf 11275395112) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1564735) (lf 52232641372183) (lf 132507192058063)))) (node (node (node (node (lf 1089541) (lf 508967238280806448) (lf 1089541) (lf 1089541)) (node (lf 55528088969251) (lf 16107044871) (lf 55528088969251) (lf 55528088969251)) (lf 140200686117023) (lf 119311441764553)) (node (node (lf 270353) (lf 17249067233) (lf 270353) (lf 270353)) (node (lf 128104447385737) (lf 105565196386356) (lf 128104447385737) (lf 128104447385737)) (lf 55531042086981) (lf 105785658223678075989245982)) (node (node (lf 1253401) (lf 3195173) (lf 1253401) (lf 1253401)) (node (lf 62126769446957) (lf 131956428636256) (lf 62126769446957) (lf 62126769446957)) (lf 128107668971721) (lf 128108474425541)) (node (node (lf 12684861589) (lf 3342715) (lf 12684861589) (lf 12684861589)) (lf 4228341787) (lf 53331750395977) (lf 16040681643))) (node (node (node (lf 1368199) (lf 9445818464107210014896) (lf 1368199) (lf 1368199)) (node (lf 99517413531813) (lf 13422362641) (lf 99517413531813) (lf 99517413531813)) (lf 292768064666468384) (lf 123709622395033)) (node (node (lf 10403111059) (lf 141303419248833) (lf 10403111059) (lf 10403111059)) (node (lf 12550791339) (lf 123157785346106) (lf 12550791339) (lf 12550791339)) (lf 8412670172895966150788) (lf 140202699579551)) (node (node (lf 101715631349909) (lf 3326257) (lf 101715631349909) (lf 101715631349909)) (lf 12148170899) (lf 120410282221763) (lf 60480052314150)) (node (node (lf 10671579287) (lf 12483338298) (lf 10671579287) (lf 10671579287)) (lf 855786745484361882) (lf 8855446076609906966672) (lf 1941733))) (node (node (node (lf 630813) (lf 140754200232120) (lf 630813) (lf 630813)) (node (lf 56628003266595) (lf 16643981329) (lf 56628003266595) (lf 56628003266595)) (lf 141300197728417) (lf 122060489244826)) (node (node (lf 83418980732527781374738436) (lf 3178765) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879686309) (lf 116561655005256) (lf 11879686309) (lf 11879686309)) (lf 118210990497987) (lf 53332488618016)) (node (node (lf 10404224882845128286226) (lf 3195211) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103916265447573) (lf 14027432139) (lf 128108608659657)) (node (node (lf 87045020344130017658339344) (lf 15436128358) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 103916399665309) (lf 6174711828) (lf 69826572574799))) (node (node (node (lf 385055) (lf 8523735135) (lf 385055) (lf 385055)) (node (lf 26940786647049) (lf 136349643374616) (lf 26940786647049) (lf 26940786647049)) (lf 14161584323) (lf 53332690034767)) (node (node (lf 47830433718291) (lf 3326229) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879702695) (lf 139652204838996) (lf 11879702695) (lf 11879702695)) (lf 360328107062231048) (lf 1876195)) (node (node (lf 981886983952621714) (lf 3178861) (lf 981886983952621714) (lf 981886983952621714)) (lf 136901614280873) (lf 14027448523) (lf 132506789159081)) (node (node (lf 1335331) (lf 12483354682) (lf 1335331) (lf 1335331)) (lf 69823350956091) (lf 51682885550102) (lf 17114718439))))))
set_option maxRecDepth 524288 in
private def p2161839 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xd0c5c548c394a228545af82bf168a0ae44eb8b8d07ca01dc29e8099034615341608b7d003a02b41f08aa907b62b4c1d283c10f3e293c50989d5113219ec2fc834d0696036c06c8225045a018c46f88e1118a232446188eb122a00240f084cf087a10040424b8d96be2d143cc887897170ee40e4865e969b05dc32f4b4988320ee25a2cb5f057e0b041578a51142a275c5a48b4d1092213459f8b73161e219c5918b8b0f461eb45a987bf0f722c6c58f8b8d0772108c20d809915a62e6400e80bd0b962bd45a28ae5171f12743894b4595ea15b41fb8b1b03021eb44338b2316062e6c3278875168a2c742728b9d171d2e6e57a8b1b0f5a06840e685df0e2a10f410d834917352e7624b871297370da45544b9983022c0c23985c9090a2bd45c78874972f04141b84b95893a17725c9c25b06dd2e4608285fa971f0fdc5278a1313aa22342c9859506e20dbc38987151046042c100849f063e2d5a5c6c9d7142a2d7c1608b4d16e62c3c4248b8b0f461ee458f87bf163629445a981810f5a219c5918b3f160621345a482bf149e284c4ea83b3018e059c0cb8899003a026433d84730b9215b457a85f90bf61c4c38a849d093e086c1b48aa9044a08b403188df11c2231446488c311d6254c4b4800909b2169c08488190fba02125c5cb5f16921e4c43c4b758f46164432e4b4d96be2dd45a482bf0582294450a89d710f21eb45a987970f7e05ac0cb81671636007404c8713091a122c2f884dd169a2bd25bacb5f16922dd43328b0f10ce2c8c5c588790f2622625c5c3af10f21e5c4274b759692198c587886716462dd4446887496eb2d7c16082bf0cc62c3c5a4886716462dd45c487a30f7e2c6c3d6867b14a228544eb83b906860074389848d0916130c2c680990d7e17e45814b898f2622244394b7590961e5c439888d07712da635d86b901312d265ba8b2316be0e941d683a907820afc16082b914a2275c1f283e116fe01dc5548b4916d12e1e382884e96d30f041a680cb14a228544eb884f0f3a2d6444c80c90cf603ec0e380990d7a17ec5814b498a9a2aa45288a1510921e8c3eb8b690ffe068c5a48b1c970b034c2ef4b83899a17e25bdc7310e561ddc1234b4993ae285459f8b03149e284c4ea873b0e720d2c1a684d509a608045bd801d015a2d225c0c26316852dee10d8849149e284c4ea85c908fe2bd439880db01a62c6c5aac009045a2d525bacb5f075a0b0450a89d710ce2c3c3318b738baa174c00e4b5f96be2dcc4248b7516f62c8c4338663161d2dee5ba8b5f16e6212c1de83bf14a228544eb842316d22dfc3d34b7596be2dcc42583bd077e294450a89d716d62c8c2118421013214f45bd4b7396be294450a89d716e62c8c5c08b690f562e0c1de83bb06820d0c5ba801c970728545288b7316462e045b487a513ae2dfa5c0cb7316462d7c5288a1513ae108c1dd83bf06820d0c00e8b7d0f522dfe1f28b5296fb29444eb854116f70f941f1807696e72d7c5288a1513ae219c5878b730a922dac1de8341068600725b5c3e516d52dce3d48b5307ca0ef45b3c84d0cc52d7e5288a1513ae2dcc0cc8b5f02ea05dc5ac8b7916d22c8c5b58b5316cd2de63d287ab05d2158c03b4b5f96e6066452889d716a62d7a5b9ca5113ae2dcc0b58b7a96e7294450a89d716b22df40b78b79003a0d041db8b7316a61e925bec9d7142a2d645be801d06820edc1fb8b730f4a1eb43df8b1b16db0dbc5b6871496fb2df40bd81970302275c50a8b5902aa2dfc1db8b7316ea1eaa5bfc473149e284c4ea884d067621e455487ad0f7e2c6c38a8713044a08b424685f115ea127c24e806315ca237c46288c30012034c05a80fb021603f45818a7709be18b430b4b7d93ae29440b38b7b96a621e25bcca5113ae05bc5a98b5a96ef226c43a4b7594a228542a48545161e0264433842116452dce0e08a51142a275c1878099100a162c5918b6710ce2c3c0b78b5296bf2c3c4338b2316ce294450a89d707820e9c0cc83ab07b60f8c1f08ad300ee2aa42a0853d16be05c400e870d0f4a1f5c3ff8b6f16392dc644d889496df1cec1a58b6d849e086c10c4b5f961e219c5918a51142a02640bd8807018e1e9437f88711636227458f834b069a08ac1168b5f15212dae52889d710ce2c3c1f1854300ed2d9e5288a1513ae1ea43d3870b0e1a00740bb8171161e219c5b48b2296bf275c5288b0f16a6219c5918a1516be2d9c3d38b69900e201404c4b67819615345288a15149e275429e85610132201c18883130be210ec2218af50806061c06c806303c223845b2c99912292d7e065854d14a228545278a1313aa093c5af853d0ac20264176826b163a1cec1b785f10fb6100c57a808501b623b64768b6380c62d8646488e096bf1ea43d387050fae1cec58e4b5d918600225adc70b0a921ea25acc70b0e1a00725abc00916ab018c461899511bd2d4e3e387c500ed2d462a386b90cb92d3e2738610969b12745724b45963602b45278a1313aa17ec2fc8105021a134c53b886b157e2d145a5c2611693098c5a3c009010a231c4cc88ec968b02b45278a1313aa0dbc39d82fb010a23b446488c70012081410d822515520f840718368968723b40424b41890211f43d14b3f8b9e174400e4b3d84d21d5259dc84d0b92172c078801d046a0d9a59cc02b0172065c0bc808700ed) (ReplayFast.packedGroup 6 0x2fa4604471996b226c400f89a313562cec62a805301f626d44e28c6d139a2fcc4e48bcb137203c438c814b039a0094010828706422784013850109862edc4ee8283049e0db45b2843d0eb20f0442583648e332ffc59d89b518aa271463689cd179626e40128021050e0c844f080270a02130c2828595176e27741898283049e2d644d88b650eae210c63b871898db3154604c9c516b226c407d80270046008428084c318122fbe3118bee98ab315463e4c6796b226c44d1801f17a62fcc4ec89c9096a18e407885ef109a172c2e48367047a00725f4c0fb004e008c5f489dd1792302262acb3b136a2d644d8802500422fcc4e4863901e20a0c143825b064227744f0876518ce2d963fa8b6513d12fa659d8be913692cee63e8b5913620df462a89cd190627145f98b3b139203c431a89d517e627240138025176e277462989e10ece31b44d1801f0dfa090c1b3872f067e0cf4257801c990f0fe421e4c5598fa2d644d88c870c52275464189c517fe314c62a89e0990f31f459dc0270046302459d8b5913620df463e4c85866611a2641cc7d16b226c4641863918c91c663d6871899072d644d8837d009a03ec0a780f118c9320611a8c7f84ce0aa259dcb591362268c00f80f116752ffe5ff8c7d979626e263dc7f70e9d2ffe5ac89b1004e008c5ff85e1139218d431c89d5138a2d946298c7b13d12ffe5ac89b101f626ac4d180270046007c2f089c901e22d944f48bff029e17cc63e805316772cec2f64c7d896a2f525ffcbff18f722744f04c7986762e1a5ffcb5913620de41be89c117fe26d263bc02500420de41be89c1136a0a1c141832104b627843ad89dc98eb093c3ac4c738cfa1b62638c4c30eb131be127836e976f009c0108bb698cf009c0128c6718db1c5c4ec4c6b849e1d42633c9a3003e1bf425a874f0e5e17bc270823d0b9600725ffc025004231825e3c9e516b226c45ff80250046319c5e38c698702217a60dc38110b92ffe0128023178e2794634885510a62d644d880fb1356268c0138023003e2ffc2f089c901e2053c60d805298d331a44f28b591362009c01188610c763022634c9e516b226c4012802307022f1a633c63b18cb2fcc4e44b9b8fde2e6a631c7ad103d306e3bb8bd497ff30643b48c1b17fd3186190828698bf18bc0788c5d8b8a17b262dc1cd02a12d660828b5896cb00940118869137a2f1c013802507c221e43d687bf0e331c644ec494791e2262c4a34941933225024b7cb6512dd31564d5801f10ea21c41f983f118a93166266873898af171c4274bd98dfe213a5acc0fb139a2f644e08027004a008c1a785e1137227242e28b59184627a25acc9a3003e21a443389bd13a20cec4278b5901d605dc0644bd9804e008c01085e1025e27240ee8bd913a931563e7807692ef26544bb4c53804e00846224c5186760f541b14be984b62fa247ac97d11a3021446888f4989f1104626c8150db9312e2d286dc9893212c3d24c218b9a3082623c47b09dd1d2e3a5884e988b16942824c438b4a19ec36e4c4187c221e261fc177077d30f63e5807698770fac43a4c398d16221a61bc4b50e551f463e787d0986b1f6439c4c338fb21cea618c6bd185f20244484c2d89ce1d3a5f1c89317c62252615c30b013130a63b1885a984f130c39c4bff804a00843c08bfe984b0dec42f4c2387d6300a610c6a10c291f463e88076983f1dec42d4c1d896217a2484c9951211306e4ee825b136930663c08bda982f07242164c15878221d2609c33b0771242e4cc890a982315243314c0f866611ba606c3e10771302e1b08730981317844e44c078d66151c3324c05895617a2601c8a110e930063ea807697ff0a0c4da4bfd8ed60e1442e4bfb8fea224a5fcc627117a216a5fbc62110c12fd6310885e97e7009c01185e097e30dec42e4bef8b8a185a5f6c67b0c292fae2e2861d0d5618525f4c02500420a0a5f3c6b70c352f962e3865e97c71afc3fe809897c30fb403b4bdf9166217a5eec8b110bd2f6e1bf886097b3171430e86150d561a844f4886713a12f5e44f887297ab27645e9c027004a1c5a5e8c6b50c352f3e2658738925326444944bcd914221c25e5c02500460d3a5e4c4e717652f1e1a789b8978b1d7442d4bc38f7e21ca5e0c63710b52efe26a85f9177b15f439c4bbb89ce1d525dcc8ef12af26444ab4bb7899a14025dac68f09aa17e25d9c5c50c3e185a5d7c02700422eba5d8c3eb08e122ee45d885a975f14042b78504975b127438b4bab914a190442f4ba98b8a188430a4ba78e5e1cb42b484b8973b163c5ce4ba59016163c04c4ba385821eaa5d0c2690ed61d525cfc21b06d12e7618780989737228c4484b8d84b61cea5bec56310e12dae42683ab0cbd2da6211842101312d7e3fd8b45913a224259fc10d02162d2a470c8c5021a23ac04248c391c22c8c5288a1516be0afc5c6809908462dac57a8b45167e2c0c4618b1b0f3e1e843cc889916d221e41e08b7d07c2152c554856106962e6610d8730971b2d7c5a28799057229444eb853d00ee0f9443c4b3f8f3e1e8415f82c114a228544eb8b3f16e602642c385450b12186c00e80c1109d2dce21186bf11312dae5af8b450f421e641608a1513ae21e45be83a9003a172c42748e1968a2d7c15f82c114a228544eb886716d62c3c2a4854716e6007404c81771193)) (q (ReplayFast.packedGroup 6 0x1e0468a4df98f0221826fbc6870bf537d6259872a9be70efc1db819916f137c604288eb11a537be3d688229bdb1efc3d24c3d8f5a1e923e6c7cd187937ae1918de9810a23ac49a4953932a254a6f3c5c710ea2f946f1c65d05d206645be8076885307140e48ba8884f10a404984269bbf1a1436e8dd78ade17e26e8c07300ea0fd26e7c36706c6067c07b4ba7974e33ce017872e9737159c2dd4b6996d22e6c046808f13f633cc67a87b919bd33d61f58cf499e7228c60fc7ef11252f8e1fc836e9737377c67988a317c6228c6798c1f1bbe2e6c3fe830111221aac6eb8dd119e135ce11b872c9737377c67980990d7e2e6a5dbc1c10cbd2da66f18ddf1146307c67985f5068e373c35a85cd112a22445db8b690ffa02640e28d729bcb1f244384de39bbe33cc45187f51aee30a43b188930d7e18143ab8c2b807e30aa6e7cddf19e6228c3dc87ef19be224c6e783a516d21e9c00a8c529bc31ff421088929bbf1af45af4ddd957221ac579432d865a1ff44224ddb805600bc2f74c1f8c56307a6ecc6670bb9375617083f49b9f33cc451889111261aac35e86bf1b9e375442d862b084a0c046ebc83f108a1f3c2dd4dd5914633cc44988910d7a1afc6e78dd1084a0c046784dd38b8a18842f64dd1906221c26e7c41d07de02644d387d110e133ce4518cf29b9b1afc44a4dcb944a02626e4c1c50c3535ce6b9861a9b8f066433148eb932a23aa6e2cb170c6e2b8a6e1c02b033e1f426e0c02b005e17c24c3c995130d36fe1138dbd879a0d2a6ddcda3029536e624e84fc9b6f1ec438a4db58d0e34726d9c7d91a3936c644d88909b5f1eb46d6c321104534de05580a50986133469b4dab84b61cfa6d4cda9147132ee4d789f1197536a64348a649b4f229c42f4da58f42199269cc61f1a71368e1fb8d349b430ee46cfc8691471367626180fb0c35366e3d083be9b331f646cbc70514b134f62078d3d07f229944508a3c9b2b021c0328d93818a05e26c8c01909d2046430d4d8f8ffe22426c6c5cd109d362e3eb87a49b131f5c40c4d87935e27c465d884e9a83350444c4d858706119a6c1c0bf077136066a088949aff0fdc2204d7d8b4a35ee0ee86de9af308ac1a74d77913a1fd44484d75815602944f8808b0a5614b425384f29ae713bc00c801b090e0d144274cd58152029c66a4d71829a28b26b7c2690ea135b63ae87509ad7341c2924d6991621be26b3c4cd1acb169427e4d638676213a5e2c89b1789358624685dc9abf19f45c14d5d867e213a6adc771186d35662e286109aaf1bf412187610e5d2ec605480a706f62ec26aac0170036175a6a9c3c110e535463b0872a9a9f0dc459f836e91df23bc0424d4d899a17f26a5c4cd194d35262a785329a8f1d6c3954d45819603ec0a54d438f92337a6a0c3f706e134fe33e8b909a7b02a405383f707f211bc51e4d3b810e27c407880eb023134e62e28b4e9a6f14945204d3581f60dc2699c21b0e2933e667c8a2c8267021c4f88133016e0462698c80d0f4534be1fb83c108cd34b607881529a570fdc1b74ba38e1a2e8a676c4c319d9348e0658d229a5303ac1b44d2787260d9a692c89d19e5348e24685ee9a4308ac38a4d1f8c5e31a268ec405110d346e3d6871297732ee40424d198156029468bc4e70ed218ac2954d158c562182689c0d9069d34462d286d69a1f08ac1a54d0d8e0a1e8a685c1870db13426130873a9a0f130c2fc4d0580ce26bc10582469a07121c24085269a0302ac052808b13e201a44d784f3097e149a67fc22b0e2d33f6190828499f7077436c4cf98cf62e4267bc08700ca031c0bd4cf587c21092679c0ab01521fbc678c7b9108533be190881a99db1f5c39c4ceb8baa05e2674c3c110f1339e1bf885c99cb06c436e4ce383a61b72670c1dd1895337e44e887299bb22744384cdb820a28b266cc49d1889335e2d2882299ab0fdc207846d07b628e2669c7d70e7533461b782790875333e24d8712999b1244262850099970dcc13d812a99930414663c3f906e1331645a88709987029c052808713e203c41b3814b067e0472660c48d0be132fe3d68878997b096c39e4cbb867a0cfc00e4cb9893e1c4a65bc065135e0d8c1b5833f01ed32d63b188af10b932ce44d8870996318ac3108a41093a2912657c1d701aa04a2656c009124e231e4cc88c6995707742214ca983b623b64768084994f04142fe4ca585a20b2c2214ca3820a0dca650c5a51031327e0ea84030881327606a834c993703642f04c9983ba1b7264bc3c3087932564f689ab013603f40808b4a99270f0c1a54c918436323e3d68714991b1db43a748df91be018a645c22b17592d761538a30918b23145ae4c8981b2177a641c0d90699301e2e68c0692bb26544ae4c7b88fa158425f4c77818204625f0c3ef17c131b62b385650e55319e136875098ab1f4c4384c5396fa152a604c891112a107c5ce4bff89d631ea5f4c7f910892ede01e80410c36283a5b2c8710fa61f545b24baf8dfa1cba5b2c07716770fbc43a49d5808a04ba4d4cb0d0c422bfa4d0c38303e60542470c3eb06c91c66272874e864f31f45ac89b116ca273459d89b5176e27145f989c901f6007c4d189ab00a61c644e0837901e2053c31a89d500b626a4012802113420a0c1438baf18a60bc419388e112692ede5ac89b10e3227041bc8c6696cb) (ReplayFast.packedGroup 6 0x1f443d14ec5812e1624761c7ab05ba0b0a760c041007a185a08dc1c702353afe2c185c09d7b16342794ebb838605e275cc0930d8d33ce0168cf29d6f169475ac0450a053ace54d8cbd16613ac636085910d8e024c0e3880d0e8a185a757c591101a3ab604986c89d571c34362c33d109d1b0636280950d813aa6048808d0d913a9e414882f0f453a962e4870b109d3a8e25885249d43071c08e4e9f8e0e1d3a74ec36506d60cf41244053814a014a74dc5c70dfe12bc2a485f10f460b7433187c116713a66005800d06893a5e0828a749d2b006c10a854b0f553a4e385870d00393a4616b87a49c4f005c19f8e269d1f1d443ac85110f193a3603981789d1700b4015836a9d13010401f87589d071e943988a1184122842643c1dd190d389e0758d9186ce0d9417282489453171c2a48543144b12ec2f44a218ed2218250ec3f90875286631b8a158eea218216ec7a305ba1eaa508c2d9048d283e1fc8b92941708a438a4a078b9e364200ec9e3003927fe4e789fe93f7272c4fd49f7938627da4f9c9d713e527c64f389f093df27ac4f749a3938e268a4cfc9bb133d26764d9899c9337277c4cd499993b626624cbc9b7132d26564df89949323274c4c84099935e02624c5c9af131525ee4d6897a807700a401d4031934a00c24a4c01f1291280e0168e26934f0bf474140538052014a027c029009d01460148050809302740244047813a011a025c09d009501260198048808f00cc023404b8066012a04cc9a70131005600a80988027004c04c40118022026200eca21003927fe507801c93f7282c00e49f7940600724f9ca15003927c6512801c93df28a400e49a3940e00724cfc9fb003926764f9801c9337287400e4999943200724cbc9f7003926564ff801c9323284400e498b93e200724bdc9ef0039023e047801c811b023400e40418082007201fc03f003900ee01d801c806300c400e494993460072048c091003900f601e801c80c7252403140099292002249fc949127d23764a488dc91ff252447f491192922442042c97b0109258e4bd8962923725ec48d48db92f6236a472c98b11c9233e4c588ce919b262c466496b931625aa4acc98b12b124ee4c5893a91b3262c46c48cb9322232a490c991124124164c8890491f7264447d48d79322235a4c9c999132526064cc898092bf26644af492f933224ba48fc999123d23e64cc88f891e72654479492d932a24b2492c995124924064ca890090db266c4364993932e21b2479c99310d923c64cf886c91d32674436408591e60212472c8f10109018e474806291c7238c03148cf91ca018a004c8cf0011233646680089197232c00444158fb2105259fc035167d2d2e01b8b4a9b2300546c84c098082302272fc6ff1cbd218e1c488629c3f0e2470f4c0d867630325d2c0411749043e01a810e864b028419241df813e077a0f0c09f03c1037e01180de86470284191422f804a08ba118c0250461099601b826489af00e426b44db8072136a26cc03909b1128e01384a28943009c25045a78146169a5d0c709174101260108048808f008402345ab814616aa2d4c0a30b51012e010804a81bb008c06e4d158eea3452713c2d91c4d3a1e4598e2c9d0702a47414e0586ee38125d8c8b317612e6e0558b9a988f01046234c77807a31da2e0c0ab0b8113ce02084f289db010427644f1808213c2277c04109dd12f601784bc80a700ec02945c38156170a2ddc0ab0b7516fe05585be8b7b02ac2de40f5805603d207bc02b01ed03e601580f8866f02a419b433581520cd20fac0a703e907ee05381fa809f00ec02741fd814e07f2028c03b00a107de05381f6973b01045ce4119807a046208dc03d023509ce01f827284df00fc137411d807a047225cc02f09710ce60548338849b00b412641f9814e07e2138c03f04e109d601f8274897f00bc25f44bb805e12ea260c02f0981092e016824a849300b41244247805a091a714c02b1c5131ee0178c7a9d0b1ddc4304e8385ae0ce2740c1dd087939fe45b8e449cfb01340a84e7b8a8e1ea273cc4eb0eb139de3dc88729ceb151c3d14e739a663142738c5470e0a20043d14e6f8e0a1d62736c6b31cd7151c32e4e698f7e21e2733c47b0ea9399633d86f29cc701340a94e618f32198a72fc7c10f4615843954e5d83860ee272dc2b9076d23ae47580849cb319ec44a4e578d56225272ac5950db9394e39b836e9ca30b4c1a54e4f85f60be41b74e4d8d0e2e42725ccbf1045239e031897b11cd11be0de846e9c9322cc7224e478c4e217a722c3db10e9390e1b681289c8318bc42f4e3f849e03ec1b94e3d8f7220fa463c8c7001138ee261861896c30c8c0318b61126d312662483b6929f26444a74e3985e60bc41b74e37857e0eda71ac3c1076d38ce1e08e3181960d324a6c999129938be24687129c5b0f6c43b4e2b8f022172431c7810c86218a714c0b9032e03e2713c20904953896026814a9c4707342334e218fae130c3a74e1f809a190c0a84e1d820a04b270dc64310c138663ff88989c2f1f5c44c49478b661bca20ac7db0fba02144a384149c2b1e0431588629c270f6c65f4e1185820eda707c86715e5383619d83b69c17173430a4e098782381e10d834a9c0b090c6284d838686360a701c4df0c21380635a88989bff206c10d8313054537f63bb885c9bf7))) (q (q (ReplayFast.packedGroup 6 0x298c51389e916463e4c6688aff07923d7c18b8b2b0456343c773834f07362b7406c80d3175a1c5438b88b70ab2125c2ed8b3511c6233c46b88cb12320124102828704a2205c79e8c5b8dae06ac36f431790d233447c9904b10d2334462d8b2315fe3e4c18b88c0a09b168c2ac8818862f2a6c59a867b0e1e3d7c1e48a6514c6289c4f489eb1e021efc37f8e6907822f842a6854311ce1ea43d1866113060abc3eb81550f6a0e840d9831698b721a47c98c5b209722dc56e8c9304361f241ca8e691ba23bce37f87310e5a20a43b88b410971316e5918a9b15fe41247af83c914ca27ac1ca88c1166a316c77986671cd22c6443783ed17c2173437f85430f521e8c32e86630612070c359801305853bce2188a6313d23bcc36c86d70b46233c48c81df03520dc262dc8c1166a2c8c57f9049150229944f58b0d0bf603ec3df86ff1cd20f045f084590696316c10d8aef09661cc2824cc83207b0f047344cd190d22a6c7c9903d116e2b741e18c9307f23342823c4c50bf1410e0ed818f0db140f64348a9b1f26230481e886920863c02822c4b52081410e53289eb1cd2171c1e08be1069a12dc06585f0a07b2cac115834f01963c042e3903ca083171430f85e8a07f02bc087503d998233fa81dc6230bd940e62e385eca06f171c7de50359fe60782819c643142940c62ad8818a05f01dc816c5610cc540ae39687310eea12e2814c5c50b8e3b82813c4b50bdd40966888ae2a047028c76c50218c5e218280fc5a5203b1f6440c4a218c86288280dc5a5104140663158b4ea02f0f0c52650158b0216fa809cebb0cc53fde7fb865ca0231edc395500f91f6037a806c731201728443d450098ce6401e06d85de98b713d42d280530c8a316c36e50058b461b5a801c1a706e140063ad86fd0f921cb2779c6d90dae069c0ef85a31de53ffe2d28d1103161b727fec70d109d3fee1e08cbe98e3093c6384ff99fda198a7fbc1c30cc53fd60ef8ff391ca24627f8c6dd0aa61b627f7c5570dad3fb60cb80b901e93fae01c80331e1628127f4c75f18593f9e7a78b429fcb28fc7f1c4c30a053f8610e834e993b1efc39843cb879632727efc6150c36137c3254f3d9db23cf27eec55f0b753f6e24c85049fb328d400880150026267a7ebcf3b0e753f5637e8c36835b17142f740b3835a02cc0b04fd38b3213242814fd183661a145a14fcf919e25ca7e6c013132d3f2e00989f09e233c4406f42c984060b241584fc9815e17ea7e3c9151686077c7e2c5990db92d66011802116b204aa7e1c4b50e653f062828a3e9f7f1c143a84fbd896a17a27ddc21d16ad3ee605985fa9f6f12bc2f44fb59212237a7d9c57b0bf13e864758fa116853e4e7c98fb190d22aca7d7caaf0fb22ab27d6c1dd14d13eae4758b431e9e177c2ee849f092e237c06888c69f531d946164fa7815e0dc27d2c2291f4723ac5a18f4f0bbe035c0678fa191be3dec4634f9f89ce186a7cec86916453e6e7a78c889f331bfc3964f9791d62d0c47788cb11be3d3c7bd4f95841e0b0a5f6c0fb17d93e4e4348a9b1e4a2cac7c8cef11a413e3e02482829f1b0f0c7404f8b8eba283c5984f898c863dc27c3c62d09ce185a7c2c49d0bc13e0e04e80a1050d3e0617a82f905013dfe4758b4311be3d3c24f85e29efb23ac4778b4311be3d3c7bd8b8511953dee24985dc9df70dc47278efb021d3de638287a49eef127438d4f758c563c227b9c7d915ad3dc63ba885a9edf1bfc3984f6d939e26cc720c3871c813dae3df89da9ed3190c7844f678c5614b218bc81b10320c5c76c4f658e1a0adc3d24f6387863d860ea843c9ebf0f2c7aec0db06993d6e00a8011007d1f0e37f87c30e613d6602285049eaf1ebc2d188189eab08ac38d4de781be23ec4774de390ea21c46f1865e9b8f21c43df887510e20ba42e38dc11bce371c0cf807716fa198c05c8eba9b8f0ba42e38dc10bda17c431b8569097601dc23e8dc69ea719b47764f518fda1d3a7a7c6730ce22d8a799c6711e653d3656a875d15ad3d2e3338b949e931eb466b4f478f66018c4c24f458c42216a7a1ca57143623b27a0c22b1a453cfe0ee812c9a471c5c691834e9e7b077c36f4f3b84b209545a34f3991d6252a79bc6230bd13cd63348f338b3e1b5a798c72f0e560b9c12343c98792089c1a54f2f92a6252a796c32119553cae19088209e53257446f4f278946037447f89509e4b1efc4384f2381b23c8633385de949b0c8421d49d3949a274c77e4f1f881e0dc278ec58f09d93c6e37e875d0e9d3c6607785f29e2f1bf43954f1581be233447e4f138ec62172788c8fb11c53c3e2ad88de9e1b27ac5328efd15b93c2e2d285029e131da442d4f078146027c36e4f05949a0054008801313213c0e251800912a13c064348eff90d62c6277ec87110ea0fbc5a94efb920a23ba77ccb7d09163bde2b488709deb077c779c8cf12313bc63d688709ddf19c4776c49f0bb93bae553867d15493ba63ff8b069dcf0f0c6874ee590d23b8e4338abc9dc33b847718b0f0d222c0a771c6810d0e2c02770cb23161a19f458c4edf856a1e9a76ec6bd0d7e005276dc5830b1a14aa6f9c2c11be53b662d1859d11d93b5e07983e906c93b5608285fe9da7070c0bd4ed18116021c36347cd8f9a01dc767c4b70e613b36184830d04313b2e13687589d930b043e887a49d8f) (ReplayFast.packedGroup 6 0x43f44f54bff96d226ec19d89bf21be003c006800b07020dfc1bd899d132e270c1fc90590c4e275c7b690df20b218ac4258859001e00340058b6913760dfc4cb862710ae0cec4df837b13860fe4036806f1726277c5ff85bb222e21143a882ff0669445e3fa9124a0b3416442a8b691376443e1a98874a0b3216c458885b16d226ec19d89bf06f6270c1fc800f001a002c1bf89970702267445789d7001e00340058f6d803a2fb6190905896d3437c5b488af116622c45f689b30c5e439442a911d1eda271a872c06b005600a40a9814f022a07e27b6d0df21ca272c005800d001e13d45f689b30c5e212c679886113b60e24887899697db003c86f90e5109601bc016911721be43944e5800b001a003c5b488af116603645f6885710a63db489bc06d005200b415482ad05fe0ce25f6d0df21ca272c005800d001e2da445889d701b222cc4e181dd115e007489b89c70b4a2fb289ec34d078244ee68d887897db21340948bed0db944de007800d001618ac88e87750f02276c7b6cd79132d2da686f8f6d10b6189c4eb800f00160034317899d10ba43944e5884b19e6276c31589c7221e26dc1c289c3068e0d145b4801d226e1f5c43a83c107463a04449840513d52da67b6885d21be43944e5884b19e6276c42d862b001e002c006862f133a443c4db83851386189c4eb8b6913d610147409139878239da89bc5a510e21eb440c4f6d801e437c872884b00de00b488b8f6d138e437c87289cb226b1274778cef10e2544ce60a834ca26318bc897c38910bd44b660a834a9edb002c006800f0eea1e043b4877b13b6265c4cd801d04563db2895c32105013db686f90e5139617d41a780d91eda270c894c3212233096c140510f9916271a885c76f2216276a50ec321143943b644a89eaa1bf43b44e7800f001a002c458911910be19044ce8875221e26ec19d89bf21be449643489eaa21f003c006800b068e2e441a2867b16d6443c4c8869113d5446687688b110ea21c43d6884d1b82273c007800d00160d4c4cf91250cf644644ed8b9113660e24893cd21132d4496005800d21da22c443a8353068a003c8928b6b13214496006800b21da22c443a8353068a443c891c86713d544664259118a22f445c4ed51218f721e8a88fc86713214476017802900de405629490150a59446e19d89baa233003c037802d222f1c3c7b5902aa22b1ffc449511384b6265a888c8070131443e44d88951b620c3c211910d900a0262885c00f001a002c3be8d0f132d44265c2822d044a441e06d9105893e440e24b8b56a2031cc44ed50eda1da22cc878d0e710e943b687689eb001e003400590ff21e2267a87fc33b21fb21a44df50f1a1da27ac4e789d70d0e2e444d9806b005600a4007800d0016219c4c890f921fa052c0a6885710ea0f0487850fd909a3a8408e90fb837e197a87cc84d03f206dc86c865ea1ef200476150f58b12198a876c89b10ea0f044e789d700d6003c006800b21ce43b45d5833b0746267c44a8ea121b243c4879cb91133943c6425802b0052003c006800b029a052c42c838919e6265c877cd0f13b52eae873806b001e00340058e9906a62eac86f899ca1db226c43a90e7109a003c006800b0cf619f46d8889513220e8c187865f21d7070421250e993760cec4ca50e7801a002c1f583db0689439642686211bb5438e3338d10a1bf3a6474583eb138626fc1fc83c11136217c86f90e19d02275a86fc62721bb2e5c4e750db8ffe277a0fec1fd03ea1b8c86bc1bb11292eae44d885f005600a40058bab21ae18bc750814b21b306f40fc50d79b6222541878425038a06ec0a54c5d8c3a317286ac0f106c9434e1e08368a1a312142c084f2a19f134c26a8b46a19b0fc41f98076a197371c43a90c990e20f8c1f2856900ed431e1fb83b8a18b05bc33150c38cf617e2860c47b09e542fe2dc86faa17b1a1476a50bb95ba0fe456450b9836e1bca85bc2430e5942d642490b3a10a1c4a858c3712136100c47550af8b8e40e47f68a290cc542b60de81f4a157230c4358abea153230c55f50a794a2004c00889f296ab08945aa4f518e0a3d42852c03916c64272851c6bd10122262850c8a71c81427e0df8118a13b15e40d98b42a1370dc417b8372a13313142fe5097819a0d3284ac779009a14a2761c84b1d85424e2589040a123004c00a803ca11f07cc0a9508d8fda1d42845c02b005e17ca844c6170b1a311a843c58f188d421624685e89a8f12dc6a34fc1814602747e05083916a21d2840c0d3119541fe2d0855ca0fb142423d84ba91eb23d434d507b8906161c2764f71917a18f47b8491b8462078448d8922a0f31ab43548f5aa0ef123406585e0a0eb028c0508820a0e7029c05586f698031f4c60050719f0608ac529506f893213f2836c02b005e17cc4e5506b814e02ac37d5069807200d42fe50678d421bd2832c5a700c625b2831c49f0f5e3d52830c55716ad3fa637e8fe8a06f18c481b4b4f8c4a2d3a82fc98f0fcd41761288fb0a0b723540248257050941660ee8440a0af1ec440d505584aa1cea829c5e920a311f4827c5610975412e5058b629fab197c7c5cfed0be13cf61ff8e8099a31d7c7ea425190d22a6c7c9825111662b746688a9b11662b741e1834b04361efc37f8f8b0e5933467738b2a87371ebc3d8831791ae238a128c8691536)) (q (ReplayFast.packedGroup 6 0x267c06991329273225472b867b127143b6007800d0016213488d837106e60fdc8899147134645144fd8ddb0c3e273c2fd867b0d0e43b28a2d11b06e221d443890e72289451e82c89cb093a178406989bb10e230ec8a2c7ad228a270a889c00f001a002c224801d109600bc01689db0e5e444c4e385a5109600bc01689db0e621eb41fb800f001a002c224801d10321f5c449888113d5444e007800d00161d7c3bc911313354516007800d00160fdc224801d080a0fe44f5899511260cec3eb899f1036034c219834ca23b118c44f89eaa23741644e5800f001a002c1b8846313d621348a285fb13fe447433389910d6a228432f89c302aa0fe405a899501a6446a8a2c00f001a002c1b890591396118c4f59143170a26ec19d89bf07f222844fb514387ee19ec44c87d7001e00340058449003a199c3678991103222843d689c310f20fe45b58994a23b41644e5837108c627ac5c288a11376270c19d83f9137d118e23189d7223a270c2028371227321340158029001e003400580fb021603f44ff89b30c521854374814ca23b118c45c89d6a21f27fc4d990ff8c521852779cb6303622d0a231c00f001a002c426802f0056118c23449398bf6273a231c00f001a002c5b4887d08921b3446090e7127217842ef86671322118c74cce6913b524e606980cf105b26ec4d987f786f23a2a231c44910fa2da446090e710f2003c006800b109a12742ed89a308c602d41b8815507ee103c33189950f320eea231c02b0052003c006800b01f6042c07e89ff136618b40a68463029d1126007800d001601ac015802908923a644f588b5116e275c4e1905913961fdc4ed840506e203ec779882d1272042c05780fd13fe17842ef89b3093a199c4d189910c5a43e40a6482d9d3227ac22488b7138610141b7824f109600a4016825304c226dc4ef8767054e20b43a84ef38fee276c82c89cb001e00340058449116a275c45b89c31d3227ac4d6801f092e17744348ef3132a24dc19d8f4f21fa267a49cc9a5003e232c49c8ef28fef212c017802d0fed3bce82c800f001a002c22488b713863a644f5880f00de00b443489950f723bcc19d887913b6267c1e0840506de0d2c21d822d04f238e419250fd845a36f274cc89d089133ce15f87a4906737044fd44498892447441989eb112622440e48cf30d7a02646f0910f1d3133ce88e883313d6224c1fb836f049e0dc4448867b001e0034005884b135a269400f89cf021604342fc84c30eb2266c1318261219d20ce425802f005a20cc67989c3227210141b790ff223a33cc4e18449001e00340058b69071a4164150877f0ece272c4e3899b093a1c4c3d688430b2a13f439b90fca273003c005800d223a212c67989c3227e1d444cd8029005a10141b7825b136e0a9c18991390875450607d8b69005600a40a690ff071d44fe1279125880a0dba88eccf313861fbc4f587d721fa1f5c007800d00161fb488bc739133543f6261800f001a002c426840506e2221c07d867b0bee186c4ff50dd86a60e8c1fa4cf3889233cc4f587ef1f27003c006800b1122224c0e483f71aa610741bc8099133a1af486e4e2d8bb60d3a679c00f001a002c43489950f7238b2413c7ed1f51181e1a787110bc511be0ec86de889300bc015884d0016003c006844908d317c44fd44498892181c23489eb19e6354c44988950ffa1fec413846f0131354e20d8e9899e7181c23489eb21ce337a234c00d0016003c303884b005200b467984690ee60ccc3bf876713b60a8c4e3899b049e127439d87130fae1eb43d2830504e911a6006800b001e11244cf884b005e00b44cb846907820d2c115883393b61fde3db873088d30034005800f0892267c3038cf3132e20cc23881cd08d2267406c89d5069e268c115877113b511a6303800d0016003c224899f16d233cc4cb883308d211c40dd83f710fa1764425802b005207cc7c98995082e09bc04c836f04b60dc44ef80fb0eca1fdc0a7875909d61912419c84b005e00b4419873113b608ac6a9834a99e70034005800f0892267c303884b19e6276c5d5899704560d2c1a783c101b226cc87e83130502093c007800d0016265c425825b13be1d444138872a1fb003c006800b1756265c43e8449109611a423883f703ce3e4c4ca8417013209bc1b7825b13be1fdc3a84bab805200b45d54607a272181a86fc4e713bd435e0e481c3077536063578b5e8dc707140a54607801a002c0078449133e181c641899c8c0f0034005800f0892267c4e190fd13d601ac015802921be1b8c4ff86290c0e052c60fd0d921ae07e2303c607022a307c44846e3a1be270c035802b00521b8c0a580fb0bf619ec6c046e3839a10f41fb88950dc6436286fc9c3001601ac015802902a6053c0dc81f9023a395c1fb90dea1fb320c4d9802b005210141b8843d21cb03ec0e6814aa1bf00ac0148153039a10f282cc84d1b81112622490ff13d52eae19982ac88932eac74583c100d600ac014844917fe1af435586bf13ae02643fe8893083a270c86c8e811366052c30390e4889311245ffc7ef112111264e78bab1d1601ac015802900163a845ff8b971366053c0a586e321b211244498c1f8ffa1fec04c4bff8cf6273c007800d001600ac01481bd029643ca5d5c33b137e0fdc2078c1f13d52da65b489bb17fe3a2c19d8bab1edb) (ReplayFast.packedGroup 6 0x45467c9800f001a002c419837121d2275c87c90591396449c07d8449003a21344d689a5003e45444ff861521fe18944ce89c70b42166c5a18b6303ae035c21e812f032213ec2f151519f2620cc1b890e913ae43e482c89cb224e26b44d2801f228e453446f88eb0ae2375a8a6c5510aa617728a3d10f087a062c0c385dea21f06440c685dea1ff213487f50f981f62134007800d00160434080910ea1d3449c218800f001a002c419837101f60dbc7c98449003a21344d2801f21f216944d1914321d2408c086810113fe26cc8a2c62d0c2943a6419800f001a002c0ed843d078e0f3c8745143849e01b4014802d05da095c1318339136e277c3b682a6a1f320cc007800d0016112400e90f910463fee7fd843aa1f301ac8a186cd0862002c007800d228e264487c8b6920b2272c4d6801f224e3d3c481883306de093c1b880fb08c6112400e89a5005600a401683131c720c844db82a7228a1b740ea81dd168626cc087814d0bea17e432284d50eda277a8a2d143001e00340059059139626b400f91271e9e20cc1b88449003a26940d886d1168610f42be83c1197e20628a1c00f001a002c82c89cb224e20cc1b880fb06de118c224801d109626b44d2802f005600a400f802d0dbe1b5c0e681ab03ba076c4d9814b228a38e41908439136e0df44cf834b04023e842be86851032043c3d6914312054516007800d0016112400e884b135a2694017801f005a20844118e4f0afa1eb45a191438e622d8c3d789daa24f20cc007800d0016112400e831f229a10ea419c00f001a002c4269127228620ca893c00f001a002c426802f005611a489389eb1f260fdc44a88a1138610044d689a50806003c006800b0892007444f89d70b3a2d0c1fc89950676267c44c87d7109600bc00f802d228a206c3d6873113b61ec476c914f9e9e401a8a2c00f001a002c224801d135a269400f831f08663d7476c5143a24e27ac7c983f7112a227c4eb88a1138622643eb800f001a002c224801d1042450421b91430db9450641084370dbd449e007800d0016103c4ca833b133e10144fb90e708261044224801d109a26b44d2801f1102370443a88791cd2272c45c87ad13b6453c4eb4f93801a002c0078f9313d6449c20789950676267c2098411089200748a089f721ce39a44ed88790f5a21346e089cb228a22e44eb89ad134a007c440914f8e2a206411682250b3a3eaa893c00f001a002c33d8449003a3e4c4f5914113ee439c73489db10f21eb44268dc11396212c1b78887049e21a43eb87d9171e26544ef89a306761d443b69127133d45068a28f9313d619ec007800d00162da4224802b005210c420288c110ce0dc437486e1132203ec8a08153184226748a5cb91139d4516007800d001619ec224801d1f2627ac231884d135a269400f88710f5a1efc4ed8dc110ea272c1e090e7138610148a4837106de221c21e87150e261f7c0d3820121bb125c5a34f939f261eb486e8870a1e30ea416150dd90f20f0486e89c3001e0034005884b00d600ac014806f113e22244eb90d90f4a1e8c1d485890a9626fc1a286bb0d6a0fe41a9811d1d02052c4d950dda1ce22844394f93a28a43c41fb888f1f26270c86e8c15087543764478f931386003c006800b07ee0dbc1278449003a01b40358029005a0c4c19089b70546437443a4f939aa6439c7c98e8aa1e34514007800d001619ec224801d11261f5c40d8819062638e48a889d7229e452c87889f6a297003c006800b1c72112400e831f2295453e007800d0016453c0e681db13ee439c23651518b221f5c33d800f001a002c23189ad134a007c35886ab0132273c40585fb0bf2266c0868d09219d453e426800f001a002c8a75145801e0034005867b109a228444f89c313ae45140ed914f8db219cc4195145801e00340058449003a22844e19149113e275c03590d90cf6118c4d689a5003e451418f8cd7104616748a6843b08860fe436a89950676453c20181dd133e26445a188ef069a0d2c48588f901be08840af88cb0ca611dc2ee514f801e002c00689a300c219ec23189ad134a00ac014801f0d761ad44e7811d172217ec2fc89b3021a05345a188ef0c7223e44a689cb0bbe177406e84750696232c11184a2a29b003c006800b078a0f348745145801e00340058449003a22844e19149113e275c33d914b0dae451c8a28990a297003c006800b0cf6112400e89ad134a007c2ce85a32046237c0ea90b10db204348a389ff0d6a26428a4c3191c9e206a8a3c84d001e003400586671065451644f89d7001e0034005867b0892007442689ad134a007c35d86b90d6a02644e782ed0bf617e40868ed910321b5c2bd8b431b823d3c4e5513984d60cac18851238cfa344288ec80b0131446e45c88749273169436f4463909a003c006800b1272042c07e89ff1366118c4fd86231bb5118e49c80fd1366002c007800d021627fc05780fb08c6003c006800b109a446c314861518421aac8918990a237003c006800b00d600ac01489d70bbe199c4c888750782439c1a690f913760d4c0a54463801e0034005893901fa26cc08589ff015e03ec426884b005e00b4231913913d6275c2ef85e10cce264435a86150c5a271c889c49d21db32744ed4939a1da275c88e800f001a002c1b883f721da275c82c89cb127227ac20789950676)))) (q (q (q (ReplayFast.packedGroup 6 0x4576873899122b719f42fd51598f2621c28abc10522a3170c4e1912783ba03640945113879a4292785cf0b220303641a68d53878222c443a45c39aa60f6c2e189e7116621d287cc0d91af1170e6a98353005600b42e189bb07aa0da22e1cd530b8643e287fc22716c543e6007800d0016265c87c89db1ed600bc0168f6ea1f30e541ed822b1a420d3c1a5818d086226b400f87ad05aa0f444a288e70f5e278c45b8872a1db104c874c10106e13a6624d855309f91a563db802f005a1dcc39945c39aa61a544f5800f001a002c2e1899d00160034007839508623a644fd911f21cf00bc01590db8b8e17c274cc0d919060d3c1688e98a11f1b7c09785a500953a6606c89ad003e32242f081910aae310e1e88bab919e250a2e1c00f001a002c1c18bab003a1a544f58e9913ae354c1ed885106a626b4035802b0052007c016908f0296053c0e681e70b860c4c228832b08ca0ee404c8bc302f615b42a38c430552436c4cd87830fb230cc39c862d139e1a1c26990df967e17ea86dc76d0e0a20044e38f490f45310e189802f0052003c006800b052209d438288010f461eb441185950b4a268c27285268b87003c006800b175600744eb8d5307b60d4c035802900de00b415182ad049e0dbc1fb83b9076e05ec182809904ea151c3b688010e92271c2e18c430b252eae6a983db005200340168333175632141518767082e09d2642c8b71909423e1c18d5307b60d4c0358029001600b407d837106e60fdc12783b9076e0a8c0df82fd023a05ec04c8e6d8b9a39b274ccd5307b600ac014800b117207cc74c846b029618a420c811ca0b3002c007800d13f618d48364f938c423db62e28dda9e17003c006800b13f618cc8364e99805600a48474d538d2a3db2298c4770a6133964ab84d88d2b339434a800d0016003c45088930836107420f89bf01321ae47454ce58d2a2284448483389aa1ce23fbc10d0bf51a5634a87f71376107c67289cf1066225433d83530056003c006800b005a0d9c1bc90f2906720cc4dd4ce59376107c35f889510670d4c015802d06ce11641b447f7801e00340058695083e1fdc4ff86bf1065302630d861f09dd1fde34a8c090bea1fdc67288a1001a003c005887110ea0f6c4df87911aa63a2e43589909aa71aec32e4ce5883e003c00585d70d7620ce45088948fef003c006800b0fee275c0d187d7005600a467285c7132219f45c885fb136603ec0f3814d114220cc31c89df10e2271c3fa87ad19420072672c7d71bb6436c419cd0919ca26cc31c883299cb17d44eb89ad134a007c08f81051722192484d83730bfa1a1427a825b219e23ac06688d3009604aa604c69516d3107c45686b111291fde20f800f001a002c45388950cf61afc0e381bd139e1fdc87948338e7213344e347f7805600a41c3814a8d2b201c88644698836118e1ed83b688930ff47b14353801e0034005835313ee439c88d800f001a002c4198371135e3e4c1a989f701f6213434a89ff0c362da44f58463034e130c234836f089200744eb8c391d16047c09287f70fb2277c2738f0b138d2da64508c0888c73e4c007800d001620cc1b880fb109a1a544ff8615089200745b489b321fe18b44eb89c718721694672846298731f7c61c4b69801e0034005835313ee439c08f911b1f26003c006800b16d220cc1b880fb109a1a544ff86150c36112400e87f70fb2277c27390590c951fde007800d00162da4419837101f63e4c426869513fe186c261861520b21ce486f864a88c73e4c007800d001620cc1b880fb109a1a544ff861508c6112400e89ad134a26cc0878efb21fe18b448389d7138e23942d28e3910411a56234800d001e002c1a989f721ce20cc1b880fb06de3e4c224801d021a04144d987f71aa627ac41686951d1726cc006800f001627dc4d689a5005600a40e68ff50296095c1c189b6905b1f7c34b88868d2b3e4c006800f00160d4c4fb90e710660dc408289b30fee354c4f5899f021a11a442689ad134a007c34a8dc110f221d44e587ad1172275c6ef8e990d0e1c4c38a88870bb608b47278f7e8d2b3e4c006800f00160d4c4fb90e710660dc408289b30fee354c4f580fb20b2272c2ee8695134620b44eb86870db1354e4508d53112920b6015802903e618fc0a64695909600bc016911288d311a40c8818d20b2177c4e54469801a003c005835313ee439c419837101f60dbc7c9884d08d241644e58695069a26ec745837706f2265c4ce825b13be04144ff861b025e139c02289c68d2b036c06b882c88d3003c006800b109a00bc015818b030e177c2344353906641644e58695228e0d4a5ebc441031210ea34ad0591396212c017802d21da32e4007800d0016112400e884b005e00b43d687af22010d4e007800d0016112400e915122a63e4c419837121d2275c87c912706de093c4d689a50052007c01688cf11be241c4b988eb17ae0c4c19089b70546455c40c87ad0d2a27ac44f889510e60e8c1a983448d2b3e4c4eb9157001e0034005883306e243e482c89cb08c6221c43486970d2a26540878677067632244cf5157801e00340058449003a1f5c3ef89eb22ab227c4484bd7a2a243a44eb8833001e00340058449003a2084411843b0fbe1eb41e08bd713d5454e18c8e4f10414546007800d001620cc224801d22a23fee18c8ffb2291) (ReplayFast.packedGroup 6 0x5340a5862f0c5a188c1c689c7139609dc5c2810f12060d2c1b7891f059608045ca8230935f202488e49178b86270c1a9800f001a002c1fb83f9132a0edc88688988baf245c30a42278b86270c2eb89eb080a34d411349178b9a447a113c5d713d627544d9800b001e003411389ff0c52308488f471d92520992373c30f0859175e4ea89b30016003c006822713fe18a4355889f112222547f9830f0bae1b9c09b81151b821be2373c629135e00ac014814d0c3207a45ce45d793aa26cc005800f001a089c4ff8629005600a469a814e844f27544d9800f001a002c2fa82270c8241b41c48997122e27ac4528ff3185227544d98227001e002c2fa864120da0e2448b89eb114a216c82c8353005e00ac01486a51d42175c0a68fdb109e1b9c75e8d5310e21494885871d0f0d3fce2e189c306a601ac007800d00160fdc1fc88951126265435786b10d4a458a6b4c2bf08420efa614c641114a01bc4488895061e2e4c4ef8c2910123c2404c85bd03d235a27edc353170d245e11388b10b86270c202800f001a002c4ea89b30bea19048368389132e354c1b7825b13be30a4526801c844f41644e586cd13aa26cc2e189c322a218fc4e38ff313d63d7487f8227080238e422081e1122a245c46b8fdaa1ff100c7ddc10d06e1089e2e189c320b2272c4ea89b322a218fc7ae89c7068e26b44d2802b005243fc46a8b43099217e42fe857101f6042c27e85030932123c0238277071a052c376912d135a269400f82271f7543fe2e189c320b2272c4ea89b322a218fc7f989eb1eba271c4d689a5003e3f6c46988d711d613242fc85fd0ae2042c27e8499091e238c46383cd04420d2a7aec3cf1eb93f6e7ed8ffb8782452a7edc34d0696034c4d689a5003e3fec463821d0442011c7ed4ffb935a007c24784c50bba13f4280855321fe011a6edc9a5003e0db41008dda9fe727544d991510c7e271c82c89cb0d9a170c4e189ad134a10141b89147021a3fec8b28c15087a10ec0f08e391fe5459634b9157899217e27fdc3470b86270c20290591396003c006800b06e203ec01589d5136600a48a886ed02960e3413b810d0c7e271c36688b5003a20b47fd9147135a269400f8b4311d6234c489804703c210f41e68fdb96c645347ed5151a0b2272c007800d001617d44ea89b30b86270c4d689a5005600a400f91510bae45944f5840506e2451c07d810d029a073421e844107820f3471c9156a2cb1a948b283f722d7227c44a5165913e45928b4c1cd029945964ea89b30b86270c015802906e203ec0a681cd22bf305421e5151868e170c4ea89b30bea41b41c6827720b2272c2fa89d5136626b44d2802b0052007c0059151029a03ec08e913721360dcc2fd85fd03460f042bc834d069623bc06982011252433c13251518b86270c007800d0016073464b91511329325e1fc8c96a2a327544d981e9039a170c4e1835300d6002c8a883c1087a0fdc20289eb113e457c0bd83bf22ca225c886c3092219459635780990612224a8afc89f0d4a21c432e8791112d45460e690591396170c4e19151087a0dc48a38441079a043471c914b13d645444d689a5001e003400f800b22af21d445a8879003a1eb44168e691686276c65c8b62a2a3170c4e1840513d6452e44f8874a26f17d42e189c306a6003c006800b01f604740df8371038a0fe4881c3b9132941664ea89b30bb24162836c02b0052002c0a781531f2706e408e4f6b8ed621826edd099118d2756005800f001a170c4e189d513ae376c7c983cf079a0f044d689a50056007c43a8879113e27ac202837106de041407e89ff18ba272c06c834f04023dac2f0855722053e4e4d689a50056003c006801f0016320c4fd908b18ba18c44e789c7020a425c1a5837121360dcc2fe909917220804463909c9bb7376c64489ca9bb7003c006800b005e00ac6ed90db1321376e4ea89d71f26219c4f58ddb0d56452a7c9c9d513ae003c006800b0cf6376c4f5869113fe18747b64ddb93aa275c08f83470b861764036806b20da227c43a889107ea07f444a86f70842108c6e0c58501312756007800d001627541a385c3023e0e3c4e18029005a07746ed836f0882093c18982a3132e09f409780d91b8227ea6edc00b001a003c2e189c303ba0fdc20289eb1f2633ec36f867b226e27ec87389910cfa27fc2e28ddb112a187c44e89c70b4a007289bcc891f27002c006800f0b86270c1fc8995080a27ac1fb83531b82272c8ab8c830cce27fc1e089910d6a0edc2e6865d0f3e22626e0c00f001a002c8738dc11322171469f89ce9e171a147e249d58016003c006915f13fe454431589c722ca3c2c4eb8f93139603642e189c303ba3a041e08875001e003400588af10a6215c89b89d5132d45462e189c31e16275c005800f001a457c4ff8f93139645948b48e81079e0f3444d89eb115e00740ee915101f604048b586d90cf61a0430a85cd132145ae4d689a5001e003400f800b0cce26442e686170c2a163433d86b701320bb476c86dca2d3002c007800d22be27fc8b28f0b13ae170c4e19167982a3a028b2c5c313860d4c035800f001a002c1fb83f9080a26544f5889b1126225435a86bd0d7e458e769809906120efa8a8cf0b13ae002c007800d22be27fc7c99151139545860ee8128a2bf3c2c4eb800f001a002c082915713f6)) (q (ReplayFast.packedGroup 6 0x30a6652834a96bf26b400f834d16be177a49cc0d301691c762e189c30bae273c11389d721fe27544d989ad134a18e44e384c508023dbc49c800302160dcc2fd85fd0d0a133438e88ee927326b44d2893911aa30a45a149398bb226b44d288f91fce3c2c6f489389fcf076c21a80df069924e647c85d9135a003c006801f001624e406f834d079a2d8c873859f132219f436e493980ba0f3c1a68443031e24e41924f6f8b86270c26284010bae273c11389d721fe27544d98347135a2694015802904ee0e347b78fd11686132478590e50bfd3dbe1a385c304ee0e34005800f001a13141fb85d90bae273c11389d7138623e47f98f6f079e0d347f390429fe7002c007800d0bae273c113915d13ad3f9e33e90e713213dbe2eb89cf044e170c005800f001a245c4ca89d513660d4c035802b005203ec085814b01be07e40db834d07820ee2262c22713ae170c4e189d513660d1c035802b00520dc407d8b77098a09dc1c6814b1aa707340fc81bb189b06dc6264b77879e23660ed843c898b175c4e785c31386089c4eb837102160dbc2ec90ff135a2694007800d003e002c46c83cd21ce264433e8f350bf22d8c47184c9098a2d0c12e88ca91b3175c4e785c31386089c4eb8371021643fc4ea89ad134a0d3446c843a922f175c4e7822713ae27544d985c3138626b44d2800f001a002c1fc83c3122e27ec5bb8639138e10f40ed81d506960d341b78371087602bc13c88d99c72037c47b88fd11d62364614c0471fa5245e48b8b778b860d1c036806b072a0fd44e183c307f2175c4e789d5136600ac014843d039a44dc0a6495984b6277c5d790ee922f245c2e1834700da01ac1ca83f516ed245e2e189c307860d2c2eb89cf07f20dbc100824f21fe3d7411389d70bb226b44d28029001e003400f800b005a191421d8313059638e413c8f7d136e1a1415385f90eda13544cd45d78b86270c2eb89bf07f20f0c64b81cd1aa5175e007800d001627544d985d70b86270c11389d7122e3db44e5862d138e00bc0168c290382070c0db81751322199c2ee849d13b6256420289eb112a39a44378f6e92b327544d985d70c5e170c1138917022a3db44e589c313ae2e141a3802b0052052c1c682771eba18b44e381a30bea0dc44ac836e9853245c007800d00163f9c0e4842313d6219c4c885cd0cbd256661483cd12b13f9e48b85c313860d4c1dc83c11fe610144f586bf1fce22527f9c5c313aa26cc11389171eda272c4e189d7069a034c1a581a30bea26b400f8c4d06e210ec0e6810f059630a47a789029fcf170c4ea89b3044e245c08a8f6d1396270c007800d0016175c4eb8f5d0c5a271c0d186bf113222740e587d70ffe00740e6899b0b4a31342218d0922a63fca2ebc5c313aa26cc1138917022a01ac0158029001e0034005814d21b206ec30c84c30bae27ac44c87d70ffe445a626c5c313860d4c007800d001610f464b83c12205175e2e189d51366089c48b81150016003c006806b005200ac0a690d90bad06b631181ac922f27544d9800f001a002c48b8f6d13f5245e2e189c3122e27ac202822700d607e44ea89b3005600a4626862f1b81313662685c31386245c4f58405044e275c03581f90bea27544d98347005600a4007800d001627c45c285df01b60dc41b78c2901f60f340a6814b20b218b41c68439138e09dc36c868d12b1313648b89eb0b86270c202822700d607e44ea89b3005600a46268dc19a6a0532626c5c31386245c4f58405044e275c03581f913aa26cc1a389ad134a00ac014801f0c5e18b44e3837101f6052c1c68c4d110e1a34368868b087a11041e68e391fcd31362e189c3080a0dbc127822713ae17d4014802d10fe370462681d5087a110436e83c10626169443a8879054e20bc4f14dc18fae30e43f189e313be1c143b38750989b170c4e18e4f080a089c4eb89d5135a269400f8efb1686034c7a783cd06992d7e1e68f4e922f002c007800d122e1ad44c886bd013201ac769835310d635a44ca49e78c1e149248bc5c3044e01ac0fc8dc10782245c5af8b7713cd2d7e2e189c3079e0f344ea89b31eda272c2fa822713ae0d1c0158029001e0034005802d10a24164189843906e20dbc07d824f029a052c316838d138e09dc1538c4d132217345af506d862e011a626c667170a1b64341895896bf03ec71c8353135a2694007800d003e002c427861b0e86130c277899b0ada2d7c13087391efa00740d88c4c9edb188c7b6505990a217d411389d713aa26cc2e189c3068e26b40158029003e0dc41b7844101f607540a6814b0c5a0e344e3827712b2000c0698b850bc20d3c338849d11c624841184959935a269400f810f1206241c7a78b6311b225642cf8f3309323dec02388c709fe09842bc84da9b83170c113806b03f2275c4ea89b313862694007800d003e002c6a983f70802100c44a8899113a1f5c4d7801d13360d2c1a68d091b82422c4e58f5d1fe6206c41082d320453fce4d689a5003e10dc18f8ed91efa1b747edc5790e7137064d689a5003e18b431189c7139616947ae91411042176c18f84fd09963df26a9c5f5044e275c4ea89b30b86270c4d6802b0052007c1b880fb029a188c4e5834b069a10f421d8c29059602bc0ea8f4f1206043a614c22713ae170c4e1843d03aa10ec2fa89d513660d1c015802901f6) (ReplayFast.packedGroup 6 0x141413e89b706ce0df44ce812506e1271e007800d001625644df85c313860a8421e843b172a26bc4fd49bf85420dba4d7c9ad003e26fc5b1893706a600ac016806b13760d9c26285d700da170c4e182f1064a09dc1c98635135e07544eb49bf80da170c4e181db03ae275c31a89b2935f0d4c015802d00d626ec1b384c50bae170c4d689a5003e237c5b188eb122a24dc192827704fa0e4c08f8f6d03c23f4c4e7495980d626ec1a9802b005a434a48bc6df0ae216a2262c4c513ae003c006800b0b86270c150806d00d626ec1a9802f005600b41b3836907820dc421d843d064226dc1be899d020a04944ff861d0c4a272c4e3891713be355c4ed849d171e205c282491780da003c006800b0b86270c26289d700d626ec150837106a600ac016836706d20f0421d8321136e0df44ce810513fe18744e5843d024218944e380fd03ae0c7c1b78261135a269400f85df0bc2155c2478b56898b170c4e182a100d626ec0158029005a13141e0843b087a0c4c19081cd03ba26dc4d9837d02960a8c07d824f06e90a86007800d0016170c4e1806b054226ea39fc8170885175e03589bb0b86270c007800d0016175c150c3f9054226522ebc00f001a002c03589bb06a600ac0168367070226741b483c100da170c4e185d713fe189c87045d7801e0034005806b13760d4c015802d06ce0e045cb899c898b01ac4dd8353005600b41b442a186a600ac0168098844f2674082837480db01ac4dd85c313860d4c015800f001a002c016806d07f2265404cc3e106d101be2ad85dc80db0dc407d806b1376170c4e18353005600a4007800d001600b41b483c1087a07340a6899d020a07744ff89d707c226fc007800d00163084745406b80d6170c4e1809913d610144d7406b80de01b42e189c3013227ac202822713aa26cc035802b00520dc407d814b039a31340fc406f8bae273c11389d7013227ac34385c3138610141a3806f122e0e34443836f0fae17e426284c30e6e1cfc4ef82a116bd245e03785d7139e089c4eb809913d61a1c2e189c3080a27544d9800f001a002c1c48859132e0dbc12d89df12b23efa037c09913d6170c89f89c280db170c4e1809913d610146378917037627544d98029005607140a580930b86270c11385d7139e02644f5840513ae1a1c036806f066a0a84443836f0bf21f5c39b84c313be2d7e382875280df245c0dd89d5136600a401581c5029a052c04a85c31386089c2eb89cf013227ac20289d70d0e1cfc262885700de25663eb8886922f170c11385d7013227544d9806b005600a400581f9023a10b4373814d0296025c180830b0e7e131442b806f8e7e01bc4e344c5938e170c4e1809913d610142eb822709891cfe2eb89cf044e275c04c89eb0d0e170c4e1840513aa26cc1a38029001e0034005802d0c860e34153876d13361c76443836f0e6e17e2037c5c3138602644f584050bae089c4ea89b3001e01bc27a84ed0b761c744db8389098b1314322471d8b8602644f585d7139e0d1c007800d001609dc1c688590eae21144cd801d099a096c3ec873e82c70c8480d40998b86089c04c816313aa26cc01580290e3a05340a5885710ea170c113800b001e003448b89950132058c01589d5136600a438e814b029a0e244cb885910ae00bc01683c116be0fdc4ac836e96bf224c44a859122220d4c0e19159077d1c7604c800b0bae047475081c516e1058e035889b183d0266005800f001a02640b1908b13f5058e48b85c31386089c4eb85d7139e02644d7871d135a269400f8f5d18520dcc2fd85fd02c63f445af8de901a617746ed849922260d2a614c5d7139e002c007800d122e26542e189c3044e275c04c89af07ee1c7487f89d513660d4c4d689a500d600ac014801f01f60db40a68f0b039a07e40db8ddf0db20ee45a183c118523d3a4d7c22713aa26cc2e1806b005600a41b880fb1aa6053238ec9d51366170c4e1802b0052100471c909b088203ec8b440998bae273c11389d70b86270c4ea89b3068e1c744e5809904ee0e344d78d490802095c1b74d498b86270c2eb89cf044e275c6df8f5d21fe26b44d2801f16863df47a78b6304a645341b783731e161b5a4d7c02b00521a146ef90e50bf502662eb82270e3a19144e589cf001e003400585c31386245c4ca89b7135e10041b7824f04c6450c4ef80990cf635da4d7c9b70b86270c2eb89cf044e275c007800d00161c744e58f5d0c8a43fc48b899506a601b4014802d1a920dc41b7810b049e3fcc82c820104c20d2c4ef83c10eda0a9c04c867b1aee269c19c8421076d02663b685f9098602643ab8423135d41664d689a5003e3df434285f9219e32b62678cad04c93fce1e6834b1edf0b2c21d4d498bae089c38e864509ea170c4e189cf001e003400589cb1eba43fc48b89ad134a0fdc0b1810b06da3c2c2fc84c30132266c26a8b4311a2242c4af815f1a910ace1a58205079a0aca6a4c9d70bf2134c26a887d11e2199c3298d490bb902664eb802f0052003c006806f00161db429385950dae199c4c88f6f0d761ae44d780991fcf09ac3ab4f6f913235dc40485be9e170fdc33d85f70e7a38644ef41638b86270c2eb89cf044e275c7ae90ff135a269400f83730bf617f433e8fd10d0a242c477816312ae24e46f485dd08ea2d2c26c4de9935a007c3688f4f079a))) (q (q (ReplayFast.packedGroup 6 0x39546ed90e50be200fc08189990f5a023c01d87150436362403880f3133e34844cb82a7055220dc23083389b13002c72a898b16a527ce005884d1caa376c87285f113163622081d0591bb6395442681030c6e18ec42990e51fa621d2081c00b20b23954426898b020621d44f985190be236260cf8b5293e7040c43a90591bb639543d6884d131643846c489f30c6a43947e9c5f1033e3f4a872c5690975438642687cf1b86434e25d85f09b13002c4d1884b007e01046c4801c8207002c4f890591bb6266472a87ad109600fc01e8041105e007408186e113e6434c4ff8bb3134636263c185a51b121d62869c00b20b227c46ed89991caa20bc00e81030dc227cc426884b0bea3aa444488a11d1227dc3c186390a322674845c5f103ba032c4d950599caa21342f48ddb091a346c4cc502f8016376c4cc8e55012220d400e85bf11621b9408189f09bb71efc72a410380161c3c4268e551316040c5a987c5097617c42f4800b007a2134020861b10a2067c077819710ea192432f889f1bb5040e4268e550f5a42cc005898b1caa2d4c0c089eb133e1f1401e884d0082186c4ff880f0f5a00ec048803112f6252431c8631133a27cc2df8e2f0be2149c0658197020626dc1a7865f045608b44c889970cfa456c3b685f901fe266c26990cf118a1f747ab88de9e1f002c387880f1caa213401f808f0076262c43a83c105d227ac77e8b53133e092c7b6819f1e1e17c46878519054e265a7e9c35b01e93c2e31c814c9ce7002c4268e729cab002c04788791f023954426884b01223c2c2f887a91fa315842a54f8185b643c27b6c2e106713c3e4268f0b0bd93956005808d10f23954426898b1e1617c47878345219a0fcc2b090129e1f002c42683e307560f948174f0b8782032c1ad8e8b869a267a739c6211d813956426865f16d637a60cc81789bb7447c4f74d5385b20b0a6a4c00b1aa52d561f5887913d72d544f54d278e0a30863ff875896ab002c3df89990f7200744c58b5307e606043e387ad006225ec4a488751842227c4fb89f316aa206440d8f570b3a0c6418f88df1a4e42c24f5c00b13de1eb43df87c713162d4c1f9887518420234047842d10d227ac4ca4c21914230825aac00b1a921ee400e87bf1332262c5a987ad16aa002c3eb83f310ea060401f8041006225ec4a4889f13e639bc4cd87150fb6086c1b480cb01da03cc4ce89fb03ba32943ee812902023dfa5aac43116a93526005898b16a60fcc3dc801d0f8a1eb419d899510ea352443489ee9aa71f5c3ec8e8913353526005833b132a212c046808f0122227c45089f313ee10941fc914906de0dc469387d71d863a2444c854b133619ec35a87370bf227fa693c00b030200f401d80311292206440d8cef0b4a0c7c4cb89a320460404086899d13fe0df4076862d029d32764358994989b0d941b4837f0491308661089ee98530cec2174c21983e0fcc19d8c2106ee09241b4819710ea113c6064c219ce626624e1c00b13852d564f78b55183f21a44ca4b5f8d3210244434b55801627bc046808f13162d4c21689eb981a219c0b7899093c71a1c36b49df913e21c24edc49f092e2d524ebc5c713ab21e471985f08ea71c143f68752939f2efc269853508f1272e2fe85790bf526ee38a8a0b1375271e12c8f810e75040e08185fb035604a24e1c8b91df926fe11489bb843e2d5a4dbc225069d26ce082812892b31dec4ac49af8c7a3c224d6c705100633ca4d2c5730b4d256631e885a8d2b0f3411683508baf19f42fc45c38d6e18522d5c4ef0c35131672a852486a7040c34985fa85430c6c1148280844f124438b406d8b2a149a035c89d112900be453885c805b22cc42e402b900a1ae444c40298caa152a007c2f7001d007e100834a801f0bc421d400d8dfe3272005c4c513c6007c4ed800b0d2a26da005c00f00160034014899b05422e4a014c01f13b613144f1802f005a1d6c5d7401f801e003400584c513c60a8403589bb0b86270c014802d12b210ec21e83130b56268c4e389cf003e1dfc4d782ad049e0df4113401f8b86270c150800f001a002c0368959087a16ac4d189c7139e26fc21d8353059e26b44d2801f132e00ac18a89cb0bae27544d9863f13ae07544ef88ef11c61a142aa855b0dad277e007800d0016170c4e182a112b210f41a9843b059e16ac4d189bf138e273c4cb83150056272c2eb89d500d6269400f88d711f6012406e85e10e22125c14182531195275615085c3138626b44d2801f020a07445c883750bfa15e412988eb1e1e3e824e3c06d0b86270c007800d001618b4312899d03ba275a4dfc2a1001e0034005806d06e203f408589b30c5a27fa2ebc2a10b86451c4e14353801e002c00685ab1346170c4e182a112b210ec18984c513c626fc12789af132e09e438a402b8bae01b403589bb0b860d4c015802d0c72349a4d7c029005a1dfc15345ab8b56271c66789ae938f25642d585c313860a8421d82cb0e2926be2e189c30542256421d85ab137e0bc421e84c5135a007c4e3818b16c624dc4d78325139609e47bb45ab85420dbc4d689d50ab6007c2e189c30542256421d82cf087a062c5b18969126e131417889af064a272c13e849d0a0a140436a856f0b5527562e189c30542003c006800b12b210ec167843d00d626ec1a9802b005a26fc4e3849b0aaa) (ReplayFast.packedGroup 6 0x2124034844514ba1dbc3bd8a55148246942f491351489469e065812ea34b120425d51a386f60dfc51e8cef1461468637f8a54888b21d442f88710f1e224c2228a3d07ee0f048358a51149a28c41c48e81145946765c18a40a0e712048724fe18f7221c271fca490d5641ca061c11d0bf6456c06180bf0cf6197c7824d7598de1d426b8c3f718dd35ae05480a7014a0d2c1a6821b01960a9c71f814c9a6f029c05280871fad336e69b8a591ae2336c3ad8a5d0ec228c46ba80fb1ad629044f680a7014a026c4d58105021a042c5168151029a032c7f0918d208e45945a3919988221f844434fe18112021c0458253224a28f41bc8fe11fb1336e8cc8d751ad6336c52051999a6e365a6b8cd3714b21c146b58a411aea35c466dca5519b629148cbca550112021c045806910ce21a47828a390b8e17a424684bb0e2611f43d686630f52463e1d6887899b703ec05380a5093a336a842c5c91f6d35c63df8d7501f60224043808b0e561cb4246821b210a3f646b88a452332032c67483509ae3029c05285e1019603646b850858e5a1cac24680fb014e029411e9085148a336e2f080cb029a336a842c4af1316172c07585ec9aeb46342fd4d6ba31a17ec69b8d75210a03ec52c876d1462463452a80ab014e02940828a2d029a463c2468d6aa31f032c04480870116178452280f119fe3f62842d18d01560294683852a9faf05440a980b7023935d669b8a59015602943af852b098602ac05385f90cf61a1c3798a509a6f27b405580a5013626ac8c69085170629046ba8a450bf617e426184d309aa34dc295848d0ef21dc42f08a3114ba3f243ec8887035e3f5a6bac7350bea35d43b884b514ba34dc61a518d8d0e2944053867b01561bca842d18f14a21a1c52a918f14a217d443e808b010e1b2439a809b011226ac8428a2d233a465c2f680f11fb217ec2fc84d3099a135469b8a41091a35d438b822b14622cfc8c65197814e02948308b830bf634dc52080fb0bca3c2a8c7d18f20d5421652a887d0bea021c0458a510d9246748cb9199210a047c044808701161c4c3d688671e0a467e033806910f22f9459c83e11fd946760448087011601a452285f91a6e123425f8c7b0bba11fc333919b8cba3c128ccc5ed232f0224043808b0b8e46564338f04a32703c42f651918a564304296518f917228f405580a7116a1bcc52e867b1b65463639e84cd148230cc3bf8a5ca3170fbc5a94e0d87c238327c7c373021604141b781af0e76133472790cf11d6087c4698f8ea09f2d048275189803203da8c3c2c10f5146061b38363033e46028c2c33b06c60f7e1ee83df00ed460e19e870306ce0d8c396872f033e15a48c0c2e900ed45fe468898ea2fb201c44c517b857e0edc18787a4a2f31dac5ed517786fe0e0402751738b8a45ca8bac7030e6145ce31085e8a2e306540bd516f90ea21c41f287d0a2db2d4c1f98874a2d316e431886f0a2c71d9c8aec26b0ea1456645091519016107444951439a722f2489fc1c7023144de01380250e3544b642688990c36071408c511f86de1f5c63a511d81d603cc0bd50f58b8e43d45f25117945a004c00a80111339444e2d1867113c544460ed86730db1434629690d10a5144360cf80f4a2172a0c5568a9f2213283c54e510397262c1a014c24f0ed6296466980690ed602240458db104ea006c108870d041e1eac014884ea1e30d9c05e8be0a1df02a405282a710b20a8a873c3c107ee02a4052844506960dbc10d822b049e0a8c51850e183ba4336674843ca1970c7c476508b891a422a864c4750bf1418604480870116171c2fc867d1e0913de24681dd194a17644f6809b0112021c4d5808b08ea13dc06585f10b9617242e3898b1e0a07fc33e8cfb1f92410c83044f788ea07744f689ab025204bc2fb80ff09ee33ec2ab84a11296254446288dd043e012a848c48d0b8a17c4065812f208213dc52050798f5a204c82cc8790782110a159c27709ea370c516862d056629227e9c70f068e02a405280671fa6416452c873d049e0a9c39c821b0496280c3eb8715041a30f282cc7050ffe30b43a88a49049e0dbc1fb90c311313f4e2618fd314b21c14817c7ff0e9d3f4e05280ab0986149c246870f015201a438987170f5a086c1538d25049e297439d87d710262d0425f88790c720f046558a2c8017002c8654f5b80164322787c00b21993bf600590789d93002c8484c01801630026f1c00b1bc53b1e0058f5a8f9b002c3e64ec180163bf2754c00b1d9137ce0058df2811f002c0474e8980163aa272ac00b1d8d0236005808c807b002c01e40918016024201fc00b007d376e0058ec08083002c0204dcf80163a225f0c00b1b9d1f4600587d096cb002c5b24b7f80162f825bdc00b16f501de005807696f3002c5bc4b5380162d4a497c00b16fd0ace87f89ed013626ac3b6877f14b229745df8ddb09a6353c20083f9168624bc4c9866722b617745c2836d08c20acc8674ddb977e43fc4f6809b13561ce42fe873d0fba0db41308ff31f55370e04d89ab1b1303640ee8695025e3e6c46a804a906b08845b14461a212177a081c00b109a010401d898b1caa1eb46ed8999020611846c4801d1c5e17c42938dc3106a21d26c4c00b1bb62664020810308c239543d6803b1e1e38bc2938567205d27ce2668c3488c3002c4f98875109a)) (q (ReplayFast.packedGroup 6 0x130c2bc82010c2218b43128a2d14a23a641318fa2887f1bfc7798a550e223024522806f0afa3bcc37f8a550e221eb46048a450cf6273c2fa884913da026c21f873d098618443128cf514a225e474c8b430fca1774333869e9de713d437f8a551812291433d89cf0bea212438b8715093e125c779873d0e76130c2bc84d70c2233d44aa4ef38dfe295438a87ad1812291438b8497093e13d433d89cf0bea21244f6809b087e1ce4261857909ae18444ab862514a23a6413188ee9d3321e41e08871036606ac3468a65114210f451e443f85f23a640d981ab087e29948c6868d0c4a294221fc7ad10f20f044388cdd1142297451e8813087d3a662be87d70f5a21e41e088710cf627b404d8b4319ea46345328cdd1142226452e8a3d07ee204c21d4cf58f5a21e41e088710c5a18945168a5119ea297466e88b714ca28f44428e8099eb302452286ff14aa026c4d588110f623d3c2378b62992b1bfc52a8c09148a19ec4e787351092022c07d81b10c2a186c261848709de144439c873d0c5a18942be82f9145a294467a8717092e325267ac24f1812291437f8a5513da02a4052809b1356086c10082a71f4a28c24e7c6ff14aa302452289ed013626ac5248bbf139e29045d68b8f093a13345c182d30bba178439c873d0bfa3a640c782f91de5273e045873519ea1bfc6048069235602ac0528527139e14928dec0bf0cbd44f645b8c3a99eb121c27949cf8dfe29546048a451492026c4d5821319ea1eb443c83c1139e28d41f083eb147228f41fc914708760b3c89e85dd0e2e156c4718063124226143d98da906421cec100822ea27b33d437f87ad10f20fac51e8a551812291452483e114720fe45df89ed013626ac24b8d4e939f1eb443c83c1139e0d2a768c2cf0875273e37f8a55181229144f6809b13561c4416982250bba17842ad80d901b6034c51688e311be18fc465895d14a2199c4e74cf58dfe29546048a450e6a27b404d8089010e26ac04587130e2a127c24b870d0e16262c0568cf5227a3b447ec513d8dfe2954386870b131602b410d84451812291439a89ed013626ac89e8a3d237a28c43c289bf1a4a451c2028a64a37b11146048a49177e02ac05480a7014a026c4d582a306fa28b43238b91020a19ec37b889f14ca1a645a58372a27b1bfc22280a9014e0fac61d8467116e0ddc3c24cf58dfe2954386870b131602b410d8c09148a125c24f844513da026c4d583f7227a28d467a8a310f0a26fc3dc914710e221e42258a3c99eb02a40528089010e0a8c1bb8cf5085944f66048a450dfe29544f6809b13563b4623089db0bb606441a64cf598121114044808706fa33d48a5864684271cd4044821304e936a63d6881310f20f0421d4c098dfe29544248089010e022c604848d090236a42f680cb0e1a262c075913d1fb136a603486ff1812469430f8a490c62294428c848d14aa212405580a90112021c04587130f5a3b4453286c90d0e46a44338a5d1e0a36a44204ed18dfe29543828a591812123438987ad10f20f044388717043601a48d28639145a18c452885190152029469288a114ba28f40ee907908861cec190824f16b9302605580a501161c1438591bf1812149c82084f29813470c52891bd0dfe21242f88a550bd21c34385898b01ca28b4222808b0112021c0758fd9016e29043248c090cf63b446928a5d0b4a1b740ee8a3d114221c443a878f238b439c44951c3909217a42f8870514b21c34385898b01ca28b4318861d1482352c52451bf8dfe21242f48705088a46fc318878323831ee466251bf810e022404591bd1e0a21242f885e90e1a1c2c4c580e5145a02dc52891bf181234fc52451bfa37a1bfc3828445010e022c76886c31a4a41043c151bd909217c4386870b1316022c044808701d63f6405c86630f2a275a8ddc3f71d0146de8db8a5ca37302b404d89ab022628b45a5840303a210f28dbd1a914c946d60bb83bca363123405580a50e02121c52a8525093a29028d0c8490c5a044c2d54c098e161c144248c08a33721245a64d0184ea0a8a4b4c9690b5133c6386898a888b11148d048258cf619f48cd44459a0229748d8844510a602ac0548cf11a0229748d8844510a6209443851b3815602a48d951b19a02297405580a9236246ce3dc8840a363340452e80ab01521e3c45788469b531e6c32e4d019a0228d40448087176236a443888750f1e0f848d88a65084a224a8d8cd01146a36a443a91af87c2367a6d4cda9149222c444d8a5114ca1a1c8d44da9888a32c46808a350e261eb4438887911360f846d44d018e1e111405480a500ce0d1c382870d1a02092c65887130e2e1eb41158a3110e2215c42982ac9a03292452c870b1a02290426691af10e2226c61a8a64a35f1c3403383470e1e092c22280890f5a34848d78a309a031c3c22286371a021e044298f919f2228c28d7c27521dd11168d78a5d088a226c532918d235146be4578444a35b1b1c30a51ab890212fa8d4cd9910d246a451c518d909202ac0538089010e022c33d918d0de6292452886110c2a1a042438f050cbe1c3405f898aa3531c34385898b1096212404480870116221c43383f71e0a05dc6cd8662a34705dc33144458dfe29540458089010e216c42f8fe114ba21c43d6844514ca36648d18fd920d629446508a410f023484518444590b6) (ReplayFast.packedGroup 6 0x258431f8cf1145925865c78a408a6f152432e443f99f2299405580a70dee0224043808b1e4a10fc67c887514ca14dc33ad1af146914de52a80ab014e1bdc67c808b010e17d436588750782193453288710f5a19ec83586cd1c7e291431a86310b8e28b45208715212e411c3d689ed1356089411687b9119629744b091650a6e0d344b88a45013626ac06580d50be2238c33a848d20fd38fe05580a70dee19ec83585fb10ea0f0443887ad171e27b404d89ab148218fc51680ff01b232242f08351136e125c4ed822b118e062c46a8d71809604ba67cce3f0156029c37b8cf90cf617e426191150ffe35c47374cf994b238fc05580a70dee19ec8358cf90c7e467267cce3f0156029c67c86f69de7093c6514d998eb21d3c14a878c9b2f029c05586f300d218c42e3919f21a5246e05380ab088a19ec37988b9147a246c52286350c3a28b45248a6519e310145cb491b888a22e452e8a3d14ca1b3473483c1080a10ec21e831f064206ac1e0870f0112021c045886914720f848928fd9003e320c1a58f5d123532564f6809b087610f48a383192069111645c8a3d14ca101422244898912152c2ea898a98130364516444594ca111452a82130112021c045888710d2219c3eb87bf14723c143d187a50a920b04734898b075a175432f86e10d42336c5244445917228f452e8089010e022c22286e1080a466444388670fbe0dc48928f0501f6302451681051492189430e85cd1482291430d849d171e130c40884fc981327b404d89ab0c5218fc31a8a4914822914086810b208e2eb45a18201118d1e3e1f08cbe888b02ac0538089010e022c3798cdb087f292435091948427365c21f844514a233c4532878f0f5a21c443c8cdd11420f0452e8a3d042628b44e7c1dd1375084e1098c09148a33c4532878f0f5a337452e870d0e16262c2228a51087e273c39a8089010e022c31691a114821ad464a8d1093771cfc36e478f888a294437f8a5518122914109843f139e27b404d89ab0e262e3c38a849f092e2904316870d0e1628b44c580ad0f1e28f488881dd19f626ec65285db11c604bc46b804a8f1f33c453286ff14aa0224043808b114221c443a8c3b0f1e47147ec4cf1887e46a452e8cf1147a35ae45b8fe099e31bfc52a8c09148a084c21f91a9088a29444e789ed013626ac8888cf1148218b451681dd19f619c46b587130e2a125c2ed8ca5025e1c3438588e31316235c05689bb009535ae10989cf1812291421f91a9088a29448888cf1148218b45168089010e022c3d68879078221a451c83e119063f62678c44514a21bfc52a8c09148a10fc04d89ab175a2e3c799869f85a63d1a222c6ff14aa30245228213087e273c3128a41171e1eb443889df0d3d084e21f89cf04261114528906b0d561a7e45a91b6888b084c4e786ff14aa111439a8c09148a212405380a50112021c032808b0d3e290467a8bad171e185c3d680fb10e221e41e08cf1022636647ec80f90456054c518837108b235ac51e8783080a3a6666e8a649b330f841f58a39198e28f2678c3c11812291421f89cf0112021c0458a2d190628d41f083eb147228f479e8cfb14ca199c35a8f048d3f302437f8a550426273c03491ab015602a4052852d0a4a130c30787390e7a093c34f887110f20f046788d9904b628c4151877f0436297438a834b102628d41e083e107d628e451e8d3d0875366651683c1088a116451e81dd087a0fe451c83e1071d33c61e080a7014a0224043808b02a20534065835f069a3f6234fc6ff14aa11146048a4500d246ac05580a50a4a130c39e87390426273c30784870a5a1cd44f680a70136022404389ab01161eb438987150d3e28b40a8814d0e1a262c3dc80ad01c61e147ec838313b63d7451e469f89ea1c3437f8a55088a302452287ad0e2a0804389849705f21cd44f6809b1356262c3dc80ad14ba1e1446387db04ee23545a1804b0202074c0964213887e273c37f8a551812291442480ab014e026c04480871356022c37986110c2a294426184870e721cf410987d719e228b434f87ad0e26125c38687b90f2a262c52e865d015a1f6c7828b4b0cce074c36c4cf1939e212430884870c2a044c678469f8dfe21e4424808900ce022c0348a2d1b32005c05f869f0cbe092c2a583e11aa61e9a6ccc087023132563338f048d3f21e44388c09148a10fc42480a9014a0224043808b017e197c12d8f051462199c1518cfb08b228f221fc67b139e1bfc52a873518122914424808b087e29045c787ad10e221e41e08cf50c36184464a870d0e1622e434f898b147a1ce439d84c7099646e267ac48709dd32564e7873518121114045864b0e1a1c2c8d0898a8d3f21c445a89df14ba3664532443f992a1bfc52a8c09148a13d4779843f0e26125c34f8e9919ea08041b94e998afa1f5c6048a450dfe295424b867b00d246ac05580a7014a026c04480871356022c292918d0de646c42618a6514a21cf4448889911421c34212898b233602b47828683169533d627a869f0afa19ec4e785f5109227b404d8089010e26ac045862514a21c34385898b015a231c465895509ae1cf417c88ef0d063a6478289798f2a197234fc9cf0bea27b44d587390e7615e426b820112aa231c386870b015a262a21fcef31812291433d89cf109227b404d89ab0f5a0b4c21f87390e76))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a405380a500ce0194034846707ee2e5c1b8836f1492093c151821b0496280c1a78d13002e006c1a083bd01960484522817b235240e430f90d2985304cc51e8c2914620e0c65b4c298116022404383571fb221a40998c29148a026c4d5822b1a420d2c1a7871705aa036c697c559188532de0458089010e0d5c7ec8133147a02a405380a5196e086c1158a310546093c1b7837307ee03ec2338e33029530a6614808b0112021c1ab8fd9026628f405480a7014a32dc10d822b14620a8c127836f06e60fdc07d846702960f048654cb78152029c052834b069e0f040658dbb08cd30a621f8a511852188c52486870c72290482385d9023e022c044808706ae3f640998a3d13da026c4d58383146208ac1a5834f031a3f2406f88f711f22314129836f0822104c7e34c298116022404383571fb204cc51e8cdb1492171461483831e8228c2614c0a9014e02940a8815301f6432c697837086af04cc51e83eb10f20d5c0998a3d07d632dc61480651922367c1b480f7017236826cfc33b1b3d32de6148357026628f41f591d10f5a30ec2278d33196d47460998a3d239f0fac43c4c29826628f41f5887d0152029c1bc846718520d8c10d91cd997e1c52614c089010e30a21abc133147a0fac43e91cd091a0d5c65d91b0a39b04cc51e83eb22750d5e05480a70112021c2e48ea50be20cec1ab842f08cd472e2f985ed0b9212ea512c0190b9628928e4c01901e9471e1ed8d9ea38714ac23d84bea37f0b3c16a8442a373156c2aa86dea36f0b341924fc58d163f128d9c19116c546c61098089010e022c433884f0b8e3c128d4c43f14a20224043808b0b9a17147828a450d02468633386d8a33b081c1244971887e4172099c43f14a227b404d89ab080a04cc518919d12e2221c8928a5d0d161a3412b832119de3d5c4758bd7233f1ec446f519d810e022404588671e0a1f5c43e8431085a084c8cf88691472383419d82c12339467e0998a310112021c109808b1fb221a41158a39191e1e9443c82c1075246768b3884ea3370f848cbc7b910f146362028b92a2cf17542e9898a96df0ab41558207049504ce5b787d70266297421f8a5122ce1a1c2fc91250e6e46cc3b38a58a2cf021c044808b026629745b787d710ce3c1452485cd010e022404588671e0a101443e8431085a084c3dc87a30f4a1524705886906e228e407d82c1181a262c7ec8343019238cc1dc4e0b810e01947058017058205e2705c08900ce262c0bb82c29a77120c2774d378ba2213a5b7c13314ba25c6202808910fa021c218842d087e2944109808b110e21a4433867b0d0e28e478287b91492173432e865f0a9205dc4b8898b058238343d283b71fb21fb41e08b6f14b1089e4578fe08267203c202843f14a210c443e81331182459c21f8a51080a21f43878a2d044e291469b8371110e03ec33d86872052292431186149a6f28b410987d70fb2296469d8a490c4634dc8cb4d3b887e2944109868718e317e46389124844f10fc52882130bb2089c524868719b617e4443864509861f5c3ec8c8d14b1089e51682770112021c04585f5044e29043168d3706e2219c44380fb1e0a19ec7054d3784261f5c3ec8a590eda30b2113c43f14a230e404d89ab0b4a127428284fd008e234c46a8953044e136c3ec88191eae2e543d8867316c5089e24e843f14a2026c4d58227171e17741698f4e8267203c21f8a5110fa1c3c10980a9014e02940448067011604cc69b8d3b145a0e24317815320d62f6c60c876b1482296440687d919421eb43d2887906c20f847ca82a29a7734dc3878133148a101421f8a5113da026c4d581dd1a761a2c346843d08820b3418c8b431e9e1b7c2d28ed914820f3c3c0862b17b628d269dc40504260224043808b110e21a443387d70fb228e47828a590b9a1dac3a8884f0e9e09a41a184e9131534de21f8a5114921a1c69b8b91145934de5248405071234dc3218a41087e29443438213110e2e0c2fc87d714b2130c3b5874e9a031f844104133a31a04cc5248cf1145a18ec1c48d36826702a4052808900ce01a48b985c50c42374c25d801b08f6185c0998d3b10c2092c3b58d00a31b101410980650c6e30643c08861071228b45cb8a490b8a374c07a80bb109d432e065834d01e228d283fc08b00d2171c2e585c90a962e8c4c5506b814e02940328fb382a6054405b80f89f4b0c648654f3d8f5a1e8a71fc42d041e0efa4bec5d3109d1a76468897d0d39365e2be8fb29b2b17545a64cf9847a0da2630c04518c13256031897c9673084c32f884f067636524b8c0c51b2a246e1a0898a8ceb21342e880f706d111162b8857d103110fe05580a7087e22d444f844514ca19ec379891b149218a430e8a2d148a25c452a86751cd125c621f88b5113e299405380ab088a19ec379891b149218a4516862514821874522896110f219d61e08c830ce925863d68b8e9237029c055843f113e22d4222867b0de6299445c8089010e019c04580690d223c1448d8961148a18d45f286310b8e19742a484bb1b2e17c43cc8fed167210b47064961887e227c45a844514ca297434b8699117228f4366896110f20f044b8811f080a32524b8c43f01160224043889f14ca258443c886914720f847ec83c1190628b24b0c43f117228f405380ab113e22d4222867b0de6299448d8a550f5a) (ReplayFast.packedGroup 6 0xd5e14185d9087e29441288a5913da026c4d5873b0e723d5c1ab8d210e2a1c4c40c881b211e08b423a85a50b3a0bc4250894b12a22314475893f00c6041c657832286af10fc528825114b23d5c39c873b0266299404d89ab0f5a1ec443c88710782228451e81dd1376003c74090a506da32ba141c089010e022c52282830fae0d5c7ec87470f5a19d23a3c25114b210fc528873b171e206440d859d05e2209233acce919050d5e21f8a5104a2296414187d71eae1ce439d8a450266299404d89ab068e0d5c3d687b110e221e445083c1147a07744dd800f21c2110c85288170ce61b7a1abc25114b210fc528873909861cec5228851023e02ac0528715171e1c4c40c881b211e290424684970b3a0b2c13c822f0a4a247432389530bea135a141ca45087e2944428813314ca047c10980ab014a0224043806501160a0c1ab8a350e8e21dc38a87130436123429286471852328c43a867511423aac4278a3d19760cfc19d8ec30a9244b4782867b0cce33ea651c43f14a20f0443783eb112646ec51e4c2984260224033808b00d221e43d287a307c20b0c00d8eab0b9a152a43bc13314ca10fc52887ad10e221e445083e1147a28e41fc90e08e8f10fc528825110a21c3c407821301520294044806714821e0c5c78bad0b4a12743d6821b1eb21e9443c8a3107c23e541534357948a03641ab8f8514810d5e21f8a51148a036414188510266299408f80ab014a0224043808b09ea0d5c69087131b86123451e85251142191c44886b51e423c121abc4f5148a10fc528825110a204cc532870f101e084c05580a50f5a1e8c63d85270f0a09dc6e18a3d1142471443b4283948a094452c813314ca084c0448087011601a4261873d0e720be43ed82830e8e13d426f83571fb220943d687a50f46152c35a85cd1c15209621f8a5101b226dc4f6809b1356348438a822d1f363e8c46a81d31ae11d1e109808b148234ec79e8b8e86af04cc53282130112021c045806909be32ec42785cd0ba2182c2a5898b112222645d18c288507130c21f8a510112021c0458a4909e617e424284831049094608f8283148209448308a35194634643b687471b760a0c520835709ce43326ddc2130eb202246dd839304de005c108820717c1412e2e885cf1315308600d826e8e8f1d1c3a28c209a33328c1288283148204cc532811f0e1e1ffc8254ca38506290468c8a4906ae328a830c28314820d5c8308a611a3243366518a48a0c304cc53287ff04a229141418a41023e1c3c428904b0eda43e4518504b887e084c05580a500d21d3c61684e10c8e12fc2964ed5a38614b2128c28314820d5c1284c2991421092128c25106e51fd644d885a850710fc528828314ba16941ab813314ca1fd451e88a1185220643eb8d9f9a56224a614c08b0112021c0998a65114230ec7ec87ad10f6439c88a47f58266299421f8a51050629742d281dd0dba19ec3fa87ad0ffe22641fb90cc8feb10fc528828314ba16940ee86dd0cf604cc532835710321f5c6958898850704cc532889d026629943fa8213015602a4044884510861d9c3d68a3105061d64137821118522e3c5224c298266299421f808701162e1c2e285c70d862242141c4c3008a10fc52883570506140c280822b1daa127451a8a49148a17142748cbb170d0d5e0998a65087e29441ab8a41049e084c05580a918521d643a884c31b3e1d9c518825304ae011428185010b32167c2489061025a07748258a3d0f5a22ac421506193da026c4d5810101fa2d1a825c43f14a227b404d89ab03a607648258b429dab041476a86d30259384e21f8a510b8a41845244d9f86ae290421f8a5114ba16941278213026629946148759098613f424e8a45011601a46cf87ad0f461e9424184ed0a96171435a8e0b9c16197a6cfc13306ae290421f8a5114ba1694127821318521d642618d9f09fa1274522849b09221c3c3a8878d04ee1cd44f6809b1356206441182f91c26074c0ec8eb5217a29242e284e9211e09944938b63118e0b34056909713163aac51a508f84021c5275ac9ed013638ca709c133087e29441ab8a4114ba16946cf824f0426299461487590986206417c84fd0936384c51e870f0ea21e3405480a50dba19ec4488899089e34cc1514e33a2fe1faa709c82314ca1cd421f8a51013626ac0ee831f0dba1b7c33d844511321fac1fb8989236610f26ddc13314ca0224043808b1142445461d887521ce3f626cfca5d087e29441ab8a410b4a093c1098c290eb2130c3a8876b1d6a28c2614c1330ffe2992610c21302663084532435786ae04cc5328213049e04146144357849e0d5a614ca4909ce30821abc37107ee084c0998a650ffe22643ac867b0986139c76a8a4884a303ec0828bc9149104ce0458089010e0d5c7ec843f10fa30a41288a39146204cc51e8e131a4132de1ed8878985321a451c82770116022404383571fb230a4516843f14a204cc51e870f0152029c1ed90ed196e367c23688b714ba38cc06580d9148a32fc6d08e2f103636ec7e3c22d059a0d2a717c7d720fe38bc2f84e338116022404383571fb230a451690ed087e294409989ed013626ac1a7834d045a32fc6d08dbb1036208c7278ed911de06240c888d7211d36ee4f6809b1c7237aa6d0c59d0fbe20626cfc133147a113c43a4cb7811602240438fd907b6)) (q (ReplayFast.packedGroup 6 0xfe451c8029146a0f84706833b06c618261048248805304cc53280c3114228f449f83f914720fdc44e8a5d073628c419082b3005228b410980a7014a021c115828106960d3c127825b0782032c52c814b02a61ffc3ac8d830c12047249fc39b14620acc0148a2d014e02940448087011624fc7ec822b06e235141a7493f8266299406188a1147a227452e839b14620c8421d83c1088210fc52882b30e1e00a451680671d3a21e406580f10f5a29146d686d50bbd0e6e49f824f06de0e6c51c82b3137628d41f0833b10ee0d8a4ddc13314ca030c4508a3d0806100449f824f0566227452e8029145a10fc52889ed014e029404d89ab06e603ec0a580cb0d2a0d341e083cf08663b64725493f873628e4159870f01520294044808700ce022c151821b127e0fdc43b8fd90496280c1a583411c6921de10d8876927f029405482b30546086c1cd8a39005228b4053837101f6052c065834f146a21de1f091cc873704cc53280c3114228f41598029145a02a405380a51a7a0dbc1b8824f01f60a8c0a5821b192628d41b091cc856704cc53280c3114228f444e8a5d005228b421f8a510152029c0528089010e022c43b8a3907f20dbc1b8824f01f624fc518837d1fb2324c1e18c97043608941a6800f03b60a9c06580af029a26ec159839b148126ee061813314ca22740148a2d0e1e291406f863911ee1e0c492873504c924fe51e843f14a227b404d89ab143a0c8412b83c1078a0f1c64f88791db236ba43bc3950266299406188a1147a227452e8029145a10fc52889ed013621dc51a837d07c228c443c83210f5a208c40d8cd70ae6168c64f893f1d6a23ac12d88d300920a1249fc13314ca030c4508a3d113a2974190809b1356100412b843b17ae0a841e9cbab07a521de1ca813314ca030c4508a3d0e1e0d1c1c68277137629147ae8b5d07362904651876d14b2336449f8876984f309c2924cd98266299406188a1147a3d7444e8a5d005228b44f680a7014a026c4d587af0f6221dc47188df0196034c0a680fb06e642c413087db1196330e2688738994702ac05280691da90e6e21f8a51018604cc532889d14ba00a404d89ab093a16942828b8f0736011a5aec13314ca030c4508a3d1eba10fc5288347071a09dc44e8a5d0052026c4d58877127e1ebc3d88b6311aa011c1598cd914810ace0998a650186228451e843f14a20acc7e949bb8266299406188a1068e0e3413b8a3d113a29740148a2d087e29444f6809b16ba0f041a590cb1376188c31c8a49148243fc2d2915319461c4427e8505099237c402349bb814e029404385ed137605325aec8790f5a328c5ae4cb1a046208a651c13314ca030c44e8a5d005228b421f8a510c72051c52085a51c5e20625aec0c3026629940148a2d04262d74445907f0bd217b442780e506820ebc081847d0f552d7643c8b5d109a171c67b83b896bb1eb48594a258c7217b23a3c0cb06d519d616087a486af03c41b442518b9a2f42061c3571482022c04480870cea3f647c880870cea00a451680a7014a030c1c1874704a2291431c8f0b0bda26ee2e585c502390946099808b0112021c7ec843f14a2094452e8a3d13da026c033806513563d744dd887b07820fd41a5834d072a08b4069893f13b61ebc46f85dd0cce23ca4ddcf5d0f5a24fc1a683c310ed24fe4f6809b1356034c49f85dd13b61c5249fc5db0e2521de7ae843f14a204cc04d89ab0d2a177c3388667104b239c47440c38cea030c3a3c0cb0116022404391331fb1030e0458089010e10fc5288029145a029c0528e2502a603ec31680c3149119d61288a5d026629946118875147a0f041f08a39143a28c40148a2d06fa28e405480a50cea0d84151824f17c519d60538029145a0df471280fb198d13de1be863901e2398a1abc43f14a2094452e813314ca169443887ad06ae28c46908a35184636b451e435790ea0f04033825110e21eb421f8a5114ba16940148a2d0112021c032808b226a29141ab8fd910321f5c389848d0e8e0fd483f90cb0be10d5e89a8a4510e21eb40148a2d014e02941be80f102a6188c6998cc2850723ac26a90bc84f710f422182f3064900a60148a5d04a304cc6928a64805304cc532827b14c2226c438802918460a0c51e40298f5a047c0998a650112021c0458fd91a421c543898a31043600a4128870f015202940328069054e43bc3c08a41093a29148e58a2501e90946246825114b202ac0528089011609d414a801b10b632c452484f3020a149c2fe84cd148100a605480a510ba00a41514283887e29440ee813314ca226c33a887484f710fc528825114b204cc532828306ae308c51e81dd04f61ce427b87ad10f219d61e083e1087a0fe451c44f78e2a13dc389427b850610fc528825114b22144387880f015202940ee90790e2a1c4c10d848d09ee1cf4709824f0be217a484580cb149204bc30f827b0f062d7227bc43f09ee29421abc43f14a204cc5328089010e022c7ec83570cea1eb443888a1147a077483c4675811602240438fd906ae1f5c141843f14a2094452c880f1a421c543898a31043619d439e8747147a13de0ee84f7212229223a3c13314ca22848e288748ceb12340458089010e3f641288a59087e2944428813314ca1c3c05480a5049e1cdc1538e130f0617c482080cb1492422c51e88a12265) (ReplayFast.packedGroup 6 0x351a51cc5911d891fe63fc9162946300e484e4a2d8e123b2a4ddc70d230d262e1828f949237161c69d47218e4241ca392c2151f011c661048d52842702fc84f40a98a52160429640a78052004c0088015133502960148013002200544fb408b8e3202260148011002a004c6e74067805230aa032c0131d8d00a60528065148200a452a821300ce1dd43bc87710ebe28c452e8a590642370c12d828104361cc424684b50a3202a2043c2470e61019e0148a55042626ec717808b0112021c0538fd90052295410d872900cd02a6052808b0112021c0538fd9148a10c41c685e120d63022052c065148200a452a872514621de40528a451b86246a052ca3d005229540328a410e4a28c43bc808b0112021c0538fd9042602a4052898b04360ab43978383091a326c516498b8116022404380a71b7525c681e834a92370194520802914aa084c61b4725947a1c9451c82771a0a029c4b84725947a0f6c6d746038d0a17e221fc4b50be1029e3928a3d17621c9451e80a7184600a452a806514821d7c3b887791462296452e8a6501571f645c640a78e4a28f40328a410052295421f80ab1492180c5328cdb137612d42548a45014e191c65d898b06f208f448d46038e4a308c51e40a794921c9451e843f14a2029c0528cdb0c8e0de40718d45029502ae0148a5500ca290410980ab095232ec42780ab091a2d9c522843f14a20224043808b0b9a376478240ab80ca290410980ab014a180a5b3c065148200a48228a5494c3103c1b746038a5a149c30184df1b0d27b60ee89b28e4b1c944f68a448e4b29840148a5504261c9421f8a5114c200a452a80651482084c04480870116123425485dd1976199c782884f22ce08f47174a61805229540328a410ef21dc45188a5d1b8621e41e083e1143a28e24f6c02914aa019452084b5087e29441098dc30e561cc43bc87711c2628c452e8a2d0642077482c491b80522954109872f20ee0d9a04dc017047a2f82032c0650f723a6403287b9013646bc43c409b805229540328df1147a0224043808b1fb2026c3b9875b1462463452c448988fe171425c409b8052295403287b904261cb4034c21b00cf35c443c4065805229542448069095e026c6e18df109ea10fc109806700ca21e443888c112361d7439689ed109e361c10583f50686262a4f6c5c514c1246e034843f14a229742d28489091a296448d85c513d9246e52e809b14b2022c27a8489188e10fc6f8802914aa370c0348871118221e42578a510b4a12344d58a490c42374c109806700ca185c4278d87016e246c1fa43b58682213a034c0870112022c21f8a51091229742d2809b14ca29146e1806909ea12e423e8bd11e0a11fc00d821300ce1ea4161884f076a2d9a5e8c6810cce1b5a04dcdc31c96296421f8a5114ba1694244848d13da00a452a848917a212bc6f88daf0426019c0328e0b0b8a361c04d834107e92f466e18daf091213d4109808900d212e400d847f08fa1ea47c0884e8137370c7258a5914ba10fc52885a5091212340148a55042612bc04d8e0b13db29244d5c4cd09f9026e4c580ad1b86392c52c8a5d087e294404584f50912311c6f88a3d0b4a123410989ed013602240438067135601a465d834301823f6451c82c307f21ea43d2854b0fae2f448a984fd1a123d8c8678a489c97122427a82130112019c04580690ffe2d043d187a50972152c2e38e4b170d32a60ea8ca89c9708544c58343058538d645988709c5f370c3964e0b8b8a213a6f8cd051b8629948e388789a0b370c5e64b39819a0d3a530c2130116172c2e484ed1316081c3aa4489891226ee0148a5504261c966e1872a891300a452a8213137629242448a610eba296426687251b861cc411e8b390bf133561ae884e967310fc5288089010e022c33d867d1e0a459c59c4725891229844dd8a49005229541098df1005229543bb8a310eba296426682130e4a28443d287d71b55122621f89bb149213d40148a5510a233543b08e0b0e4a12245328cdb0c8a19247098d052361384e0148a55047a03c42f885cb0b92262a244c02914aa084c0448067011601a43ff87a50f46284410482c3067612245ec4e0b805229541098df099ab00a452a821319aa37c63988dc380521efc52a4cd599aa00a452a885109ea1e2c121821b011602240438dbb9fb20d2c1e08daf805239a452a4cd59376292452c84cd005229543b98cbd146126ee4dd8cd49b07005c07a4cd58052295452e875b14b21dcc518825b06de360c51e87b9179a22dc66a8a649b0700a452a8a5d0eb629643b98a3104b60dbc1fb912514ca1fbc449882f14ba02ac054889d108530a64608870937730a43d6802914aa084c0448087011621e439883c10436360c825823d1375360e10d83c104260224043808b109e0d644dd4d7187820d2a614c43f14a2169440c87d7185200a452a82130112019c3df87a51cd21cc410483db058530a60148a550fae084c03380650f7e1e947348731185208241fa83a92096213a6a2c0fb1bed34f60788d2586fa0d9a68cc24306ee0d8a67bcdd3016e2ea266cc63b19470e244304b5d8686213a51ac2d1059a0a024ddc34b1fb124fe108826e873709bc159c211109d04ce103826e81871d74430402982662994014889b018500a6159813314ca030c4508a3d0e1e019c1cd893f07ee))) (q (q (ReplayFast.packedGroup 6 0x11a43119192a4a303c40d64e139c261102927c6fd0ec21d42909c4e72425493663d8526a4931afc924524b913a47ca924c6bd00c9491e0319245930a1ed2921c175014d3cf630f8f3ca48324f413d523f8dc217a291ec6af22a948ee2748040a4731d843aa523789d21d6291acb7f10f547c643891f1210548ce008801513dd48c62c881c9061e004a18dcf6f06360a1a067c0cf137d48be2e885cf13dd48b640188011a8d48ae49088e2a4531524848522789d213ac0088040a44b06740fa5223802a004400989fea44346ec04487431092186a90fc3c72045487623485ec85bf0aac15482df0671486e03b84b70bd14866039819b0b7a1bca90bc7090e0e00f25f0cbe101ee01c41245215808a04aa909c76d0ead4846404880b1a8d483e0298645029d483676e85cf0c351bb6029814f02961bb43224fd38d4e3f4a905c21104160a9a904c33f067a27ba10bc7a70f46085c161506fa29a41ba903c0ed06c90f9e1f483e700ed48166e99173033e15a403b5201a402197a901c5c717ca480632e816f0a8601da8ffc5d30baa266a60dcc1b18d2190c3c351fd8c42356272dc3e31cb547ee44f8e56a15b1bec85686f09b5f199c6d751f98ed200b28fbc2370e5d47d611a8362a3e721d443891f18f9e3c3a78ec7511e3a1d528f7c7ad194147b615e8012a3d721a455d51e990d62aea8f3c7590ea21d7c27651e59016224a234c5c508d22aec2e3886b1601478e4348b0c9d9f478c1f883f31d9d478e1ec8c0110f147861de81c102f50f6642680f306d10f5e1ec83d700ed11a62e28469160a172c2e489ff23c2086c11e8971154947863df91df90921cc425b91dd90f2476e1f291d987c601da774c87510e20f946004ded909237b2767c84900ee300476744698b8a171c580846916db219c5864469a3ae17148ec85cb0b9227fc2e3884d109211a43d687a513761f5c4028ee918a61cec445824f076e383410c83c11c0e2a92234c5c5161247644268469159e171c5808a0d139a172c5b683b7077e38341e083e507c6055455280771da605ec44a88990346227c3eb8b031032206c2d2831f06322b8481184b103b619ac0c980cb01aa17cc31c8a7296db47642e285cb0b9227fc1fb884d10922db28ecc5c50b96172416089fea3af22748b751d3916a45ba768c2d51da13dbe1688f6e818f18e42f484b10bda296416280c7094e267c7de8aab01de123454e870d16a60adc43c87a507820fb454f91d315521f5c0ff8a33137221a455987ef0ffe2abc5568717141e0fe4117843d1246076c7ab88e6a3a718e406385e90bda12c40778a5923a60f8c8eacb5310f1474e54e8ebb02fa378c44f8fb0818f031c8c551d1876641ca8e3c7f10fe600428c5c0e5144900a6014918aa2ef00a48bb5181805246028c2c029230945b6014916ca2df00a48b751838052460a4e1c0291385002e014800a9eb700a47ad4f0f80523c3a77ec0291df930060148c009bc700a46f14dc78052371a3e6c0290f993b060148ec09d5300a47544df3805237ca72ac0291ca9004e0148012802300a400840158052005276ec0291db91f4601487d096cb00a45b24b7f80522dfa5d2c0291749013e014804e80a300a40284b9d80522e7203bc02900ed2de60148b7896a700a45a9492f805224ba8e2c34b069e1c5c0c6855911c5470e116871505aa0d2a8ddc02900ca004400a801300821d5a8d9c7b90f4d46c642685c90b960d9c11a803ca35f03c40ce90d5109a17b20abc8e302ae23ba8d4c2e5049545fe0cc817aa2cf0b9c1b44fcb805200547e54dcb80521ae435d8dcaa2c721242b485f0a2a72cd42028ad8a26b00a43558e571122108c5ce86110c3244ce2e8811887bf00a41ef512d81da0de474e50ef91f22452873c0290ed2149c2918643009d43860148b530f49434e308861b0c5a0462867c0290ba601dc29f865ca19b00a41f283e3074e01dc2a186609f9b00a400a8fcca19702dc08c50bd88420edc18488989cbb072472e50b390961d5474f90a5861a09ba84fc5ed0be218c425d509d8052004400a89eaa1231ea43d183090585415e18f9056a11700a40098011002a265283bc7a320ee1e9a83fcbbf20f30fe46a750778e1a41ce18382c2a0d72b144358b14a0c300a48b68870a09700a44598ec09feb1cac399852d0e0601341234fdd8b0e120c2a54fd38052150c03b81690cbd05665b188c701a2056405a4bbb8eda2eea7cdc3430682267a7cac80b11313e4637a86f70c4a16f26b2c1bf1ac92ede0e48bb69f031d6c3a84f638ebe1d427a1c16f07793cf627186109e77199c5514ed9809a0a8a76acbbf1a9d3b2e2ce88189d93096c130822e9d8f168424d84fc9d8b237c8a488ea9d6b01343234e99883e10747ec4e95822e02322bfc57f1fb9392e0828a689c5f16f43784e1383aa408a6f8c62b1235370e13482a89b77189c3084daf8cfa1b5a6c3cac104562a126b8c1c50849359605f81789aa712746b24d47805200447644d45822603e40a94d3b8afe157c2df4d0583f207ec0cd804d029d336e15787aa99771af4615c80511213026403889297a313cc5d8c5290a56159425f4b6786020aaa532c04d0559297618680658052019252cc029032e01da4dfc025137d276e01289da94ab00e48674a51806e3cea524c09f1fe929164258e94948327747a14a3d8f96) (ReplayFast.packedGroup 6 0x29ac0ee840508794ca65648add264f0fe41d052d19092171c7f08c7b1d4d4aae99485090a3233742468fe11ad621e441488b525a212c481c8f0f264e067c1fa8f6526623a2407292ab205b41748169335880a2ad2968c4bf18f601cc03a865d0cc63fdc10b8ebb017e025c968533390d22b1a998c617016e376a997c70d23da1e92996c70d056e1ea2992c16902e64c9403b532b8cba4c8c3315329a0a21e243f68d0ca64f197c95a8a5901724c967b2808ca647070c95d4f9382a6389c7c9814ea643414432e531f802205e298ec3f915a94c6e15c87a8a6331dcc3bf84baa62f213c1a183411bb513c619d84f0a62b4b1415c87a50f52151c40653138bba27ea988c59110194c3e38f8e710ec22e1c3ff92e1127e1d62986c84f1d560cfc046530b91662d92984cadf15ea344457d530795fe4c16559930399122a02980c33d067e376a51cc09514714bfe55d810514d54bf61f39278a5f30c3c44852cf8bba2ae2226c44d089e1be2960cab9256f21a457f528991422d9273dc2b700261c3473d502da0ba2aec5cb8a6a9cd70f9c1b24a39812e10ba215c8b31c810e9e21583a70e3e39a41f183e5074a01dc2b087a889e30f7c1b443a7885613c42e3887907c60f941d3902d00ed13c62158c7b25121ea41d2887888971dec3b4880c87671e8c3d388490766198a215c44b0e3e4b1427892c3096e10ac9628be51cd64ada278c44b0e3e4b1427892c1039228e400a904f096610ae438928d08554b06225871f258a13c41fb8537209e1de4259877120ee39ac4cb801d1cd24a341e08a4d13ed39ae2ea8e6b002141de0e0808d0baa197a827d2f125f212e2225c4f120ee4b0c827887910e24ad4225842b911a10aa95ac5c70cba197c82892bb2569413e27890772586171c18792f7209e150c28c85ed25762f9496092cea5f746ac434834d153946ae1a68ab2a0ef31ec95f92f71d1a4b6432e8a390b2246ac03a90769d1b31ec74680150cc612fc42492f980ea424297bc30f1dbe41da97ac0110b12468e2ea91a29a530cfc69452f38c3618443178212a5e3158423e84b8a5df21a459b5103a2062a325accb5913614bb655d8b9114d54bae82e8ac8a5d3025c21252e7a476185a972cd8715394b8628492e0a5c72b044348b2aa5c311ec27652df86fa0d9296ec01100394b5e7ae8f46888f22dc96b844710f54b6e35c865d25b3174c2ea80909d1b00540088e8d097d4b5e45b8842a5ab06646b252bb81724aea969c5d30baa023a968c6170d914a4e28b85650981404e284847b097913c6278901325864a4c00952cd8c0a13b2961c1c903822f9295ec32115a94a4e38692c4a02713c400d901325261c0c39392a3257a004c0ba81c90cc2150c16084b90f4a1d7c3b8880ca57b0d0418582bb04314a8e210842300254a4e9519012a513212494950138036005c94488490e3e12fc63d807320261972944c4f1257a145c28e851925861c9c3af877909664b14009928903924b1400981c10cbe4b34967d28d084d4b3642692c5002606ec0e283f7083e09cc10c82b700ee21e478783c1033e442c0a692c9869a4ab496480d925972e4c54552c99726299a963cab9190629aa962c30f060e1e92961c4f118f64afc009830f0f454b064468870a57b006c25e84b90e061c9c0398561257a4afe0e481c10cc14af600b801300ce05e41838663109a086295dc19702f14ae611a8218a56f05e40cc8878a56b14642f652b18e262b02159c2b30eb113c62788097012a4ac421752b3952a2b0c56b901715594ac65e68424a55f053c0a8819b01f14ab658e8ac315ae2ab47c68a7aa5372b1456c8aaf163e3e3453e528d96fe21e2278d28d09e114ee1bc90d489e314ec04b8095255a13c46b5842c89e31dc435c87fb253613c2956c53b003612fc63d84bd00ea1d943bf929310924ab4620824ca55b025c43c8341074a4a7a955cab3153633fc595453ba51a14ea8fac37f23e94a5694a8b04a5532c743438b06a54f2cd45848687163d14ee29d92a30eea4a72952cb2d099a2baa951cc7b13754a8654d8a4d15b94a7e1398218a53b006c25c856113754a6e38183411b194a66585868716414a3694690f4a51f1c24427453ba51e14ec351929790f221c41ed88c0a52b1a1c58d5293a51a198a948c36306d20df407b528f8d7214ee947853b23b94a3e330928d874e21e2278c7270e060d0400d84b90ac215943308593076613c43a48218a5170f9403b52898d4e06ec3794d499a921f64382899aa50f0cec7f6528596960dba941c0770a8639527a1c3df1e854a06185842ca4ff06fc05f811ca4fb054c74280528a6f174c29b527b881610345a1527984860ddc1b5527790921bf430b86150b1a33d293ac6ad0d5248ce0099232a4e7159437d4f8f86661d9c1554099867602625dcc25b0e7615ec7c7837306de393c26b81af177148269048368a4e33c942e3880f078249b425b8b7f15ba230464b834d198e032c090903924df18d4540526d9c6217c2935c4a50a4e157c245520780ee0f9c9034dc3846a370a934c84f067a0cfc020526790960d9a91cc6fd04d248e2932c6fd0e9e1d643b0826ea4c7174408b861aa4c31c143ff8c2ca4bf1bf43b0925d846e2e9a6abc48d1aad496e1908cd6a4b308fc1b552578c22185427581151a8d41b60ed81dd20d9495646a8046a4a7)) (q (ReplayFast.packedGroup 6 0x145c31193368a2f19ec5c18aba843b0f04246864d0a32142428b84b50ebe1de425987711e1e2dfc4608e290d9a4b0410e935912de1f649c492b292df4d644348a8515762a7455a85dd19364d6c1908b5f1e56110c8a681e112de19da10ed2c114c627a45648b3516622a6c5868ab315ba405c2f0834b06420ff41fd80d3043a110c52a81cd1cca17e29c8cab707fe2b2a9c7c63523254e362e686a10cb94e2e05f803c97cf17345f3538995860ffc56b5387838e4e1a94cd299166d4e1e0df8660a70b21a455c53838d4e19840db86f6a70306546c9537f81de17b25bac54716e94df655f868715753dce7b98ad8a69b4d3495d537ba1164de64349232a59f1b3c4104c458d421874622504fa5e212e482787a30f524d7c039801726c2025440652c98332364a714c6a1188b173432f92d50c31236e3cf86a7269a197a3cfc5470d46197232ac655097e21e41e0887113be337494487270e3e0e9c2468b5111b619ec35d86b511124b84427932f0f461e949a28561134e0b6c3928f0f00ee262c176808f0302067c0ce80ad01821e7c25c878b0bb2491408f8c45165a2bac5c18b08988b3f046228b0315c228345838acf154a16941a684fd01be132c47c8abb08922d0a622cfc1259241a42fd85f9069a043406f88f711d613542648ae88f3f146428e84b50ef21e7a46dc65516a212fc43c83c113be337494487270e3e1c3c1d3848d0cbe386432e81990ac2359403b8f0f058a0ad416d82e1263e43840d181b702e61f5c046884f03fe0844714878b09de09dc1289245023e236c5968aeb18b22c2246dd07511b62c0c55d8ae1139a2c1c5678aa50b4a0fe46638923869a13f41b780af0996131c5a548dba0ea4b241a582311246236c02392cf26ee31145745377a0d21cec5df826301094b3e58e8c5915c94b265508aa91ace2ab2922c051071e0a8a714c5190a3a12d43bc8e290f3f442c0a692c725924d9c9b28c8314ce287453646558f3e1952643cb07172229ea32ac5c7097e4a24393871f074e00ac725875f0ef2321c3d186551131321e2ea92cf2116029c0528a0f1f991e7e25f89df0b9a171c2ea884d10f20f0466e92890e4e1c7c38783a7091a024c35d808d1eda226470c87d70f3e12e43c592f10a9a37443d48661055e083c0aa9327190e34941be80cb054617840218adf188a2bea643c34716b2491455d8acf190e29ca922d24514fa4a9465352459f82491456f8af91a9629c2922c5dd248a4dd42d286cf172229ba922c5e126b6233c92288fd17223f2406e5327957e4c9c569479f81262134393871f0f3d4dd641082cf1031491683a935b0bba19c43678063248a20623cfc77909664a7c3cf82b70cc205a403b5373802205b415a8076a6e30a44233533f95762b3c1fc9102a5f72be45788b8315bd4b3e4268ecd25a54aae038816d011e0b0a949cf07149d392e978904f26be004a25fd2ab1c9621242e385d510e221e425f84bd252631ec1e080730a32147497d809501264cfc3d192cf118220341f5845908be1db407c815320ba4dbe9638a9ca59f4bec0498e4b1092171c63d87a90e321754046820f055e1e8c94984bf00e612f428c933f03fe14742a688790782404c95583a7091a1aec9a28bcd0cc21e146e88f6d02aa09dc1a382a306fa2d643eb936f146e2b0455f8ab9158a4b3c339936ca6df0e849b3935b26ca41d498e936d8e2e1c4c3d8922ba45608ba9b2c3f915b14d6e2f0818f0bb94af695e8a92a5f7392c2e384bf00ea01cc63d85d510921e8c3d49361212142e60448a2d1b9d392e9558e4b1fee150c828887916fe146428b887125f6230435390b90cbd4bee7258ff718f6414428c90390196150c43c83c11e1e1aec32f8fed069a031a725ce4b26b64d9443c8871256a0f04370903901964cac2a18f0f25f54dae7ec8fcd26d3343c4cc53659c964d6c25f84bd18f601cc28c851d0cba198c9958d650cf61a8443886e9029a4d0697688691d1b2c34745cb911501392e95583a726821e0c28c851d0a123a3443c84b1207221c495a83c1251a3c3c06592bb033e23041fa90f50d6a222417082db265e3a2c8c580110622093c1a683731c962a929aac0b700793a3625f8c7b00e61974331932b02f2359433d935502aa005c35c86b51d1a201c3d38879179a0abc1e081f9029a4d94976536787f22b329b2c3a107f24d1e5679343972229b29a0d2ab074e39c49a093470f1a4ad428c850926864d14364533f8d4e4cfa9b1c37706cd4d860bc91ed0b2219829afc7a306121ea29aec86915814d6e35293210cba197c28c851718f61bcc0db92b4a6b321a4562535790d22b0a9aac4bf18f601cc03a86631fee359475d80170c2e3abc36493538f4e025c1615351900e3b7a9a7cf0b029e0e0c0fc534d81262034992534b8126203215ac807056a1e929a4c17301194d1e3b68e710e0a414425d93210f46198c039880303864c7a9a2ce190e0a39c488a86bb1112349c3d2830501114d0e3828e710c222f2435b8d47245a1e943ac82b513154d063828e71097e31ec03a87a91fee47b4848533f8cc21bcc0db8178a67b202c1358758a67708fc1b1533986ca0a741b452ab99ba4b4495593190efe01cc03a8561097a4c84331932b1fee21e46b581551d7640e47f083c1238e1b8410b87a7012e0abc3648623265221a455f8ab5266f) (ReplayFast.packedGroup 6 0x4f147344727a7661efc37f873104364eb49d393c10f9a1de41218237048242442a18e6910e24a34460854300ee06641e093a10baa197c35087268f9b4ecc3df86ff0e624eb49e087cd27924f2e1f58e68a793270c3df86ff14221e943eb905d15864f1e5c68a848f9b1efc43c83c10f994f1617287bf0dfe08f4787854321214f0e4348a9ca7831efc65953ada7661f2465993ad0dfe1cc4122823d212239a42a18f0ea75b4ecc3e486ff0e624eb443846138b9a1a843128612a77f03b41b553bd8c36144430a53bb864620829dcd1ff1aba266a9dbc5c701e617c29dac16d0cbd3a0e3eb8e8283af075c47653b38e46049a9d8d2010cc221343cc83bc875b0eb459b53afa5ea3652659c1270dfe1cc46208871275a4e9c9d78e6907ca01dc2a191a319654ebe1728e68a75b1bfc3b98829275728443d253a98686175442751b5868646d29d3c5d30a92122c3d1858f0ca94e96186880ca747137c24553a18696267a9cfc1270e614e7637b851f0de9481e1bc92069f9700447e54cf38fe633ca2d5c0151a8e16aa9cdc5470fe21e8a9ccc5e90be203c432453978e021c0c01e53958ba600540ba8664a7272bbc591901b16694e262ee8af8a70f06e437a440f881e42ea9b5caf50b4a2b7a989c01326254da612d8a8a8c8b13c419d82d90c894d36020803d0c3113063ae876909814d161eb83baa63b2adc5448ae9141e2b2a98cc309060a1d62987c1d51685049e09380190ba611f424088790cc63fdc42783ab1bd1499e35986b70029476698e8ac096eb2a8c1158a8a96bb21e425591d88e3f4cf43c6464587be0eda1d6c40515b50e9e2e98ff716ea4d7c00a4127a61e21e41d68645024e0e9c9a983e507c621c403b889b10a622c42b091a31bb63a22225c80d08961d7482843ad96ba191409383a7261e4d4c38f8879268a366c8d18663011e02441d687a7101a2224438471f824e191443c871f2632158433183ad0f4e20a4438471f90f20e9c093930f26a61c7c322926726994d4e4dd865921e54d361e093451b36468c4cf9369132d366e42586591b3538461a08e108e3f39a438f8645024e4d169a2856123b54d163319329875a1ea2879c341265139c635d834302ee35a497a4b5d824e0e9c73889ad16ba0d04160801319ff05d41df4b5da1e61c14322812724ce2d7467f876d097a040c4274cff891a2d7467f530f8c8a049c90092d187c621e2879c645024e43cc1a08bd8a1e7191409389ad25a21d7c3b080530eb639c49338e6910e24a5c1ed83e3071a480433d86e10dd21a8435392f524463f5c87952d1874e1ffc700930ea53b16342c887588ddb1c241da4645824e499c24685c70baa191437684bd18f61e044dd8cfe8ddb171c32286ed0baa173442481270eee1dd497889bb0f46268c8ff89ff132e1f5c6d5c4cd1b55404e5988aef161a352c54046ed8eba1da425e46458c8a4b44093887910e21bb42e3864518f6175442487a30f5232cc444929c99ff267c4cc8cff132d1bb62e3864518f612f42ea812724ce1d943b6887907821bb494b8e351ce226ec4d6936a8ddb171c80983a7268919163768127269a14642e392f10b9a4d4c3225361880a2b5a9a9c5d510924d829a6c6ed26994a761d686608ddb171c93385d50ebe12e403980f90ec21734093848d10e221e41ed929d13f6267c01e85e1071a0364376899ca53b049c2e3875f25394d362e3934d25e21754424812726a64d868e989df19654d4e093887907b6171c93385d5269a12e403980f9091a4d4c01d89fb133e00f404685e101b207e40a6899ca6a7171c093929d269b049c99bc4b323b94ca616083bea58f084c30b43d586760f5429d52679882049a732c369028e0d8a71ac1750d4e1982659c9bb012219563d1935f1019049e2468127196638d44388879116222cc32a8dd109761e043b4910b20ba364e5608cff15091956093887110a621e4787856124e238d4093887907e63c3c2b0865507e221c442a8cb3097a1e04732884f2656364c9334e6590923992756c0971d593aee32e86631fee3abc75d86c9002e4d4a938c5c7265617b2732c7690ef64d7c69887a321221ea42ea844b012a4d8271accb3024e1c7c3b7875d0eee39942e38f2510f212dc4278e3510a617b40cf80bb16ea01dc081934d1eca197c90787d70cf621a468e8ab4a41f2b245988a9b141e2b72827cb8d150534c69af8b751a61399609387750eba1dbc38f904f196732cc0934e4b964a2a5456b8ee71559364e1068d90988b0fe456b496f86d20d8c1c080f68cab21343318ff71b2512fe2778618843b17745664127824e39c425f87610eb619544388879043a0f0438f896f11824a341f583ed07de11642b084b721221ea4725905d002e08549c38a9d01f2363490792c692df21e41e08871117225bc25b8f0f0f9a2b2459a9271156525be73892f11c961ea435382af0cc2055499487cd90d22a145628ab50a2f10145264127897e19544388879043a1c7c24685170ee6413c25b85c710e221e45bf88c116ea13bc6228f0f0782049c393c869156e2b0c56289f31575049e59a8b3115de2c345598add099a0d3406590390a0213f431a8a81024e110c40a87388a2f21c443c821d07821c9c38f878b1ad620a445a8ea70f4a158497882db1e1e171c3e68199033e197c81c905d156e2afc5618ac9156a)))) (q (q (q (ReplayFast.packedGroup 6 0x19c434f47cfa38e001c8ed87cf07ca0f8c8678d9527c227ba8e3c875105e21e2675caff15922b7455983c319d533ce620882f22dd33ae5598b9506962bbc115877f1535275e1a083bc906320c49f187d090730c1c1dc44478cba33ac33043b39aca186a1d4c015214d0bae1bb823f0545095646a93e684671ee409393c120c220e49e64007a7ae001c393823304aa4d743dc8127232e01cc03a8543279a468c4dd882b13321c2c94142558efe0bac574935713ba295c3dc8127101e310412a8aad163a4fcc4eb8af885d71ee409382eb0b8e21e443890db078220e40cf93cd278201dc1f1926d27850bae3bf8277101e0bac43489bd19e50bae3dc812704aa4f4c949844725f6173435b939b05d60ea43f991c724ce27ea175c0730a860bac8d189fa87530ea494583b30a9227ec97a82bf23b646d2223c25521522f4c3dc880f1dde1a7c223888707ee4d4c9e788291fc14f3e3dc83a92516396c0398543279e4a0a223c7d70fc61f94223807300ea150c9418ba3279f468c38589a2888f1ee41d48c41101e4a2c1d985470b76111c9e7469f972a2e3c5d686730d3d4f3e5508acb23863d745b1893716860c9464f43a990961e941d4887884ab1ee445a825523b621ea8bdc3e305724c6c42583bc84674f5c003877f0e4e08cc5928ae717064f3c582423384664d5c3dc917b109247fc43882c110521e92119c77f27ea203c8e08bd3252621a48548233156e2ae49f9c49d171e2eb479993f284671dfc9fa87b910e221e441490cd0a6e08cc6ca8df30b9a27fc5c189a2a7af1c9c00393d727f2470494a53f98cf64f3e2e693cf26b94fde1e1843aa7af19ec9eb93f58f72049c2e38be50cba21e429b887121b6150c4148a59264a0f8c95d53d78efe1ee409393d727ea470495453f58efe203c5e991c127e24fbc43f90a918b22bc424e8bad171e3bbc9f9d35b0d3d4fc6570868715c94f5e33d87b90b9a4f5c5f2865d0bd2436c2a1862327823fb29ebc67b0b9a203c5e9823310d233ce55b8ab9146e12745d68b95171e4d6c2ad869e84671ee4679920107c60cc415c823327ae46d44fd53ef8146027452384cd0a054fb61eb918c8b6f15ec2b98db884ab16dc12a53eb84c61cea9f4c5c70bd14e6e386939b27d2004a3a3c21b0e8d48a600d870b24514fa63f9932e85d71c2c2a4848b19da3952119c233056e0baa9f3c0470a094f961c181f308e14f8e0ce86f6a7c3150c4dd53df9e86150c3d44cf38e1615249cd8cf327293d0e19d8f4300ed4f5e17591b5043608cc5d689a2a7471adc15f80109be71c341a08df299c7018c5b1896d19c541563f1883299c72d0c2d48ce2a05b1c2c2a493a2800f1c9c3c4800720aa171c6b587b91fc2049c43c93c10bd2410486d88b50c72067c03b83e320594f560248286a10321a455f50558f76150c2da84b10ad5271e04f80a10881001e3938789101e001c52b89dd152a2c9457c87b9024e4f548e08b1d1dde420482a8aac800f001c39387890f72049c9ea89c710d22b048cbd1db232d271e3dc812727aa47044e38a8b15223bbc8408a8327ae35ac5434fcd80223f329ebca2f13ea26d43dc880f2222470c47389830f661c4c38a89db01a6282e674834c938f47043dc812727aa203c4e38a43139242045518b75141634841a58dbf0e2e0f3c2ac8f46a1031ee49e049c7a1521ee44078eef2526271c84053d18ade1ce2840c80f27824f445e98a9f20ab470c11590811a41271e12c93d31dde2f4c4e39111080a41529eac7b90a8616d42b553d1916e48d2945d18d1cb64a2a9e0cf0f10f14156434888720aa1f8c9e0524387be0cec8c6c3b9076e05bc9eb40078e4e1e2433d93d12382001c95485cd26ae45ee3dc920105720f8c5ad91b513361c341a0939b22f6490c1de40078cf647040038a910d0e2a342e6918d10d22a128c6c7b924020ae41f18b5b236a265c3868341273645ec1de81751f99001e003918d141735ac56642cf83ba46e436f85510e25001e3dc8007013e02846b590591475001e12c93d323821ee427a880f000e08a438b8497059e4f7c343868b0d1a23bc4ab84d710fe1ce2167ca0b27a62f4c4e38ed1059e4f545544007a382001a9efcd6b15a5001e27a8007215321a485453d587fe310455f42558f76049c9ea400784b24f4c5e986870d161a3412a800711dd096612c87e50e754f762ad8712a7b7028404e93d984b60a129ebc2b900ed4f563dd93cca7a700e401b873ca7a319ec3938b251526470494a85cd279e2b046b58a0f15a94f3e3dc920105720f8c5ad91b513321c341a08e11273633cc1de81c100254f362a1856a800f255c00353c98b8e18c42f453c5891a346c09353c196c60f4c7b08b428c130b6430450559da2282a167c68d0d162214203905504aa23bc5058229059e0b5446b82871956012212ac68d1f55001e003825509ae1cf296bcf4f23e3076c36f4577916a47c2298c5770a6142063d9898311ce036c1a749c784561c5c6908559138e42043f193c108123b4496b53c191d625fc8e187b2a38b0f3c21e508184561c5c24b8d2120aa36fc8e29081069d4eb60ca81f49967436c31c8fec96cb254425047278e4e4ecc9d68b6511721bfc3df8cb30e621f349758241046e42442a1928ca75b1c9c9d98add0dfe1efc65987311592086c3e68c9315654e8607590da8f9b) (ReplayFast.packedGroup 6 0x24bc473909710ea2514460843107a13aee00387270f061e1413b8b9f11b61eb45a981810a3a13d43668ebb1bff1f645e987150e2641d440c8c35045a15446ff4ebb8d9a193452d89e1143e4f1438a8713279208b457d869f893e276c031869f170914765578faf146626e428e8aa90e2a206c7ab8c330596423c915451d937228cc27a86cd1d762a8c31893c90a3a4ffa75dc7150e26206c40c8c35093e0b2c6ffc56f20c9236e0938727000e1e0c46d8dff00e601d42a1939b279a16b432a8849252e3aea6ffc727000e1e0c5cf84c5024e4a346ff939b185137fe61493c910f20f048ed8dfe91b7049c2628727000e1e0c2e688db251a150c9e686630a1e147c96348db8e4e001c3c184c51852049c2e6902d27361a8431288db0cbe4eb4379850f238d4d8615c91b49bff21a49b74c27860a083c13a49e78e2a276c0858df6898b1c9c00387850f06309c5cf8dff155a4d841c184c50a3e18e428c862d15f24aa458385fb01f6502c3d68b53030207b471280cb0bc2286c52b87150216276a262d361163a0e0c02689e725522c1c9e285fb01f617e40a884c3039a13124f3d361070601342e694030f8a2d4c0f6815302a203bc0cb8c0713cd500e2e68383009a21e41ed8b7f07de150c331932b1aca053a6ffd4030e4e001c3c28783184e0e0c02694070a3e1464619824f1bfe1eb4a05c879279a2dfa6ffc7d91bfe1c52a03c727000e1e143c18c2726c2501c1ed8b7f07da0fbc0148543024e15ac28785ad0caa212475d86631aca185aa03d4030e4e001c3c28783009a21e43d693fe93cf16fc331865f18f6279aa02c1770121500e39380070f0a1e0c6138b9f0706500c1ed8b7f0052150c093856b0a3e16b432a884910e24cac22f8e62a807278452d93612806501431692a7161217ec39c84d309aa2cfc39d5405a8064d8458f8383009a21e43e28b5303da054c0a8819701f64f1439c8df709862c242928c070b7d500e9b08b1f155e287c4f08a5b0fc61f94a0186390c5a2bec5848eef1bee21e43d68b530e2a1c4c0c0822d13b62d8c0848b42a8070e0c026887916a607b40a880fb11020dc29b0c383009a22e40f9863f273a419c3538fd69c5318e42f44c27a6c2501471494030f5a24bc6139356944b171c5124c278e4e001c3c18785009a4ffc28f8c26a807001c7148c28984f1f640268c2710d218b455a8abf1b6a2aea714d40526c238a43d6892f280538a639380070f0618fca029361024e4e6c8ed93570fb22f4c83a8c33186a130c7148869156a2aec82a84d3080a2cfc1b85405a6c21c9c0038783278a5014460940710e150262a191daa80b5014a03c92f26b150169cd93fda3b64d629b0c00726c2230443a5361973e1c9c00387830f0a4ff48ea88790f5a4d84a01d3570e4e001c3c1863f0f0a01349ff540181de40e29ffc7d91032165461353618f5a07bc03881810c7e01340b793b1034219ec35080cb01de21d43728c2715ae2ab457c9361160e46641a7822d105a177c87f87130aae2902613c7d9278a309a9fecaaf23aa21e43d687150e2608b49ac81ef0302278452d86cd0c9a05bc0d080cb01de2bec24f883b0bbd4fee954888686531f1c4d3832921c21ea42c5880ca79f41849e788c0973f2e7c1f58727000e1e149fcc37710f21eb438a821b27eb0d8c42693f387d60d8c1b5833d07d621e43e28b530f8e3d0c073932b0a922d527a1c16f1cc23d0a5cfc00726021c9c5cf80070f0a1e0c9e793d700e64f043d693df1a664d0603993c1268219ec29b93e3067e0cf44f553e38a6e01cc9e083f306c60da414a80e7032e27ac330870d0f3208629efc07327820fcc038833b02de4a2c7a193b1060e0b0435186a721394f3e9e793d796a6049c9ddd3bb10f14f3e31f837d01da07bc73153bba0c23c3c437939b8b664f329a6d34d10f14d4e19d83e118824d3696f80ed16a52e7e39380070f062e7c00393019182418297ac3e110e9499e2df8524a38f084c3094b9f8b9a189435082330cbe2e7c9c64e038b9a189435082330cbe4e3481685431e1e4f043e38b5314b205b41b4823526992e7e2a18f0f27821eb43e3871514b22e7a679c2dd24052ee60429023127a4eea41dc0630d3f25d433b453f83620dc213fc2c1043109f60cd819d06c908ce7019300800f35ac003827d0b8e471c1e08fe1105e049c119926d156508ce13e91c71fc220bc09390db116a20ec2e382330efe1a7c0038cf306c24e849e0939901e20d7c99586b30d6e0144151853f2466099c01f427d8e4e001c5958b3104661dfc5778aff0d3e09f45918b8f101e19ec7998bad05a627a45318add22223d1a13ec67b0d422e0c58642339ad6001c393869f0f12499c59184f5153619ec5958b31144e298c56e93c5046617642e385f1238e41042f480cb07822c3431c8a8103ba3a046558ff10dba04bc09481af05e609fc13e87170e7643242b98f39094108ce393800724ce2ee411992ea9773001c393878915fe13d46798bb91565499e54d8b2b24ce35ac56e52678aee2acc45a8ee722de2b22867c8b710f611c40f687d08d3f35ac34f4bb996562a6c1158b310e2e125c51389e914c62ee2675c63923252ee65dc8eb28f9f0924106820927bd1a7e00387271656471c3e783c104662acc687834d1536032c9e290db0efe2bbc4f48a63101e2bfc8e08b2319d6)) (q (ReplayFast.packedGroup 6 0x196e42483c3087a0d340e680cb0342055432d8cdb07410b0e43c87a51cea47b416d82c29b472aac11787148f2b0fe405242ef800e09dc177865f0a6e2d4432e854327822d4c3ca879902d205b44f5801304ce39aa177c007264a3fbc3c18da32761087663e820315aa2b5c5008a3b159a2b4c56780a5043a470c1b88bbf05da3d3c83f420387864fdc10182ef0741087656a8ad7140228ec10e8acc873300440538fd9244626644bd803113f60e6498953b18c9a21f4a10889927622edc21253c5a7a64f147bd88cd04c20dba9e2caf715ea0b3c06f53b187ee31f4176865f02aa080c56a8ad7140228ec5668ad3153e2b3c8e183711ebe3bbc9e2420398fa271c6f58f6f04062aac55689f915522a8c5528eef177e451c9d88370a0ff04345a142039ede271c9fb83c3087a0d341d0818704060ac44998931125a239c490893504620c943d78713093e125457c8a0920fe2bc29decad515ae280451d8acd153e0876567821d07332efc1cc4deb938e324c5558aad13f22a8c5528deb0e2d368e9de8da31c01508656089bd146e2afc55c8a9d156a21b477791c31eba233a992c5c70cbe43d429b865d02d2150c5a99324a5d30254974541f922a078273ac8051ce950767e9865ca8371e440b48660a833446454247c384821f0a9ebc6ff27ad4dce9979373011d505e2a382dc82b305645a1541587860d32a09c1bb038a05420acc1590f621c54165881aa823173432f81bf27794ae61bb823506d539ae19e92b888c30ddc7354399892e11841a583991a9d503e1978466a81b02549748898a81701cc2235407941e2cbaa01c7c919b94c7e0db8195263d4ffe5078a82a7f706c434e53f98376109295dcbe521b6070495d53df8dfe4b149ebc7a50e321cc2679c54719e54f3e44e8fe097ff22745ff41579242055a9e4ca5727de28fa9e2cbbf2763043447653ad802600544cc539b95ce2c945c18b04a68b2c945738c5916094d0657c8af118b22b7a963c5db0e2d4ad61e1926c9fdf1ee47f751ab884237cc04750f5a56a42d62e3865f257617c21d3c70b0a920e9a6d2c84902ee36948da4fef99ba001a76ac37d02a60a7c1b54e038d6a22426f5c4971da91c9e21192a3002a00444fd451f822600f2262c88d23a21992003cfef086213147018b230e4e2cac5988007166a289c4f48a630f061e1413b864d216a2acc28f87ad16a606044788aff0b8e24e438a822d173e4f1482085f11fda2f9487a86c90346408c40c88230fb637aa49cc0ef144923c638a822d0e26147424f8b6300c624dc4788b9f0646208c811815d020e24e27d9c04d070618b49574b9f8fba1cec178881a8a3f3fbc7018007024e2e7c26290b515662bfc28f8a8101b246aa28fd0b51fde1c9c00387830f0a3b041c1804d024e4a3443c8073279a117c28f8fb2a35733a48d55235869e471e38885e098b71f744088c5b168542d67f784c50e4e2cac003878507d64fe27f7c4c51c061c9c00388c115ba2cac5138a6320c22acc9e288710f5a2d4c6d087150e26060456483c32356032c75d90db15fd3aee06989da9c071c9c2628b2b000e289c4f48a630f06380c45c8c3b15664f149e48aff0d9a19347f787ad16a6060434f4e03898a2b743938b2b000e289c4f48a630f06193475d87ad16a606047018ab30e2a08b49e2871327922bfc28e849f01a6018c1a683c311e1380e39380070f06131475d8b530f5a2cac3c293cf27be1c5410d9341278a380a75dcadd024e4f249cd8aff27822acc85a8a811d76036456483c3235542d659a8add024e4e6c9e08ab327922bfc3668b2b144e27a4531811f1d762b241e18f5f238646ac069851d0f5e2d8c48a8c97198e40b60d381e09f47171c43a887107c23c3c2b485631bff4cac86d44c5898a1c9c00387831bfe2c9459387d91f4640b45a987c70f8a42d4443886907ee2b04945816f109a39849a250b58cf64a542e6920126b940b639380070f0613146ff8869252e2b027d1c8c110d22b046d092969bff37fc5558fa315aa22e47f78da126b93fbe45c8127273648d27d1cb25164e1f644348ac11d761eb45a987c7125e368440d816f276219ec3748887034210cc7184ebb824e4e6c8ee4dffa7ae4f7c9ae4da1925e21d25cfc5c721b64a5c94688db8a864caa28ec71513b61c4a262cb9f0a3a2ab42628a7b000e2cb4393878311b61eb45a981811bfe2c746d08ebb15f23fbc40d93c51f46410417993fa9fdf147400388db0e4e1e0c5cf84c5155a29ec5968dff0f5a2c746d08ebb15f22d4c0c087e11f472ab458e8da113ba286c38a93c50e2608b482090db25523fb45f290f50d92068c8118fef14813aee58e87c716a62cb44ee8a1b14ae03644db8869158624bc0b793b10cf646648768c831a260b447d14dff96a6060455689dd1436295c3d6864d0d9a1a7c57c85c70c6240e49e490b501d2129c9ab83b513351a7e38a8713045a1a7a46ec8dd12a1279e7f685ec8a3b1c9c00387850f0613d45cf88db0f5a09dc5a981810a3a3aec3ec8dff17a61c543899075103241349e98c35045a1674031847512a2256c25089e709ad3aee75d80070e4e1e0c3c28277173e131446d87ad16a6060428e93c50e2640b42e390db20823fb40cf8be521ea198c364879921ae4d62816c7ad14fa1c541168a1f13c2296c5a9818115f64d6424f89db072a) (ReplayFast.packedGroup 6 0x2bc45668cc914e1516e57f94591591515e57f945716690ffe56c83ff253551665408ab328862b72a2bcb2b161a2cc45919455a8422bbaa29cb27155e29f487c8a96a84b50945954de5915e3792a28cabf15762b24a27ce4d14d54e7644d8db1112a0c3c825939ca89b283c5465383a7062a92a25caf5159a2a8c7c68a70a893460c12182ad05520cac13a5183847a460aa23c55710755116320838910c9510e1e18c82a8831cac39692f1048208dc848543f9b5a0c7c836543da5e250ee9af87190f5150e61c4885ca86f0e0481954358e021caaa19c3f914d950c61c49032a85f229442d542d89861654291542785ca01da07bc0b9032e03daa0eca550bf1506656e90bb15023e3455940b3816620c42e38dc710a617b45f285e9032e4f165a98126a7072aec5818acf1f1a29ca418c0b3106236c444d8895061e4e0c9cec4250382226c6d888710f2219821ccc39915894e0e41880b311363b026d5c2e710e520c605988311b56378e4588f249b5702cc4188775048a173473588531bc509163b787770eea09149a4942725d61f6482e8daa848b1dbc9d987bf04894d0643a8c551e1d20c605993c5268222c443a887110620ba459d8dd107ea06640ce86610dee151c9ce85bc967721d459d8b7f16fa159c9c18446a68302cca0e9419268150ae82e8a85284e02ac9a4542595662a6c87c8a80a83b02cc9a087810efa3ed49ded41d26914d069e280b3284a509c82593bc93571f649a0942b1f5612742d289ab23d550ae572942998b22c0aa13d05d1585509605994250ef64d22a12c0b32837089c3c353c581664f143c0941b28223ed29e2d3c51f69508e4348b30a81722c443a88711e1e158c2b3938328155046a08906111625076971941d161a2bbc57f8b23284313346a9541d8fb221a455d8c59156d50468f994111589506e05994198f024d2aa08d1f3274d4ffe9e693c0a7c71f645658c59159d4f764598c3aa78b02cc8f9904b26924ef69d68ac9276302ac54253ada75a02ac90753ad90d22a6a9d3c869166947ce45791f2a7133ec454e5377802226629a5c5cd0cbe197448d92f2a6934d6459a5325861609d298fcb270fb22caa989c09526954c0e9818afea4cf01040489266a5bb171c31985e89b572aec5428dab156d357600992dc81370cf404d42458dfe1cc49d38245047a42442a3931325a635740475313901a4f5a853c49d15dd41fe03980750a865074223507380224eb27dad35716613e4e07883810c763e4a7d5c869156d39ee103803e9cd717347354e7580320462735c611123619726f5ca0f151537a62e38de299b714dc9a4865e9967177c605c0db1d752ee608583709703176c1a647c38faa08ec398439f981621e21cccb2d15b2283c54b42f3980221e439882e507e90b0e55f8ab5157627b4535421d9cd2197c172819900ed02ce7f780b30f0a001c94486ff0f7e4ecc398821b0f9a28443d287d70406087456b8b8d150d087664993ff1559080e5618ac5150a2ad419094188167001c05993b30f7e1bfc3e192890e6248a410d8243046e39a41fa81990cbe17544fb89951926267a059cfef000e1e0c059889f273a45544028807263e19840abc79113bd02ce00382ef000e0b0c40388050fae3fbc3c1864d0732212442685d30b8e17342ea80b302ae080c0d1808d03fe08d49f18b532522049c9e083c107e23db42a193cd0cc21ea42ca852102aa0abc4c582a3264e0df45ac83a126ce4d9483a882126ea0bcc1fc8ad515ae28045678bbf1f55080e009909d10f24f041f981838a86111a0abc7d710fa2b0c51b908b1576068c9bb88e88167001c1618805100e0e642e385cd0baa174c3eb8fef04ee19345c080b3011a055c43c941b16a5055e0ff81a30fae19341e08c7d02ae2b6456a8ad7140228ec5668ad3153e2b3c39d91c304c63d7c5df8bb882af080c1cf8157030610f2059cc7d1fb2004c05290a70f2a08744bd801d133227ec7ae8f571fe6331c7da80b2970321f4a10421d9fb21e5410e4399800e0b0c40388050fae3fbc3c1827710fa193432f85370cba05543cd85430f22213c0938879278203141e08de90332068ca0880771966508463e82c50732080c56b8a0114762b345698acf0e763d3c5df8b80840731f41018aad14662a9439d873907f20dc42698cda84070fe41014cb399664fa266dcbbf167d0e6663e82c50c9a0e640d18deb15562ab451989f915522a8c552873b177e342466d4deb98fa4ef46498deb07f20d3421e8e6b04050e6673d83989cd7061c0ab4deb803e089439d8b248587001c16182ef91423b02161c007264a3fbc1778849109a174c2ea889111320b0c6d18b5313d608d49f14da3a782196e2a187a2858709dc1fb85cd109221f4326942105861eb45a9886f0cb50b0e326887d284231f41fb88790f4a4b1416183c11ba20abc16d907303460e8403b81ff0302055c56a8ad7140228ec5668ad3153e2b3c8e1836f177e336e1318faa82af31f46f589c708763dbc66d8aab155a2abc4fc8aa915462a9411783191dde2efc0ab4cdb9ede271c1a680b102c2243448788fb1242233c11888f1278a286c57c8ebb271123c62ab93dc8cb7060443e864d18fa196c56c8ad515ae280451d8acd15a623c454f465b98fa06042ea85d3138e196c5558aa91546267c38a8eef03fe3dbc47189211b45))) (q (q (ReplayFast.packedGroup 6 0x412c458887110ea0ba41e083471ba20fd40ce90bf256e50e42de86fb0c8221a46415439916218f44348add0f7e2cac7738a9b25671e0442d50bf91623f826cfc63d217d320e6418a8097371efc75d87190f492a264228b9b107d2576034895d1586508c35c86bb014e2a24453947295132b0ca118b070d761ae40538ac315ae0f0c57c8b1d1b3e226c5968f2515862b5ca218a7b1136029c1a38b25100e224c1fc806706024acc1c4886315d2169424e871704362a226cfcd9f07ee2e5c53d8de528722c946878a9492bb412c4ae5473883a3022a2ccb91222d4e6e008801528e5367e45187fd11252576034867b044e25745628ab51b3e4e6ca26cdb315914e6e562867b0c9a21f435c86bb1136422c1768abb146e27f45c18ab710c62a145c685fb0fb64e0e0868deb93262d0a6cfc67b25d925760348deb0cf60d1c4ae905d1b3e4bec8f1886917062bba97dc643009a1e0476d86c9038e06f470f4d9f868e21a4a2c495d80d2089c6f5867b0d721aec9c1895d16122b3c44d8d9f25f651326cfcb051136488c5818a0f151a0e244318ae10b4a127438b821b100e224c033830115130a8c4dac0430a0925764ae80a511362e0c5658863150e096c4038d9e92bb19344da895c93eb1efc9ef49b591363e2497d8b83141e2a224d1c011002a004c4d1495d91364e6c5078a9122220fe45078bb9145e26d44fa895d15254e6e431939b17062b929cdd39b07f22ee48888b83138a28fc502895d9dde0f0c1a6834b18160894116895ca70701a435d86b90cf6226c1a394752706488c1fb8c08a8eb2f2c5c88a2b286617e4a25c4d509a64a126f5cdeb256d4bee1c48dfc9bd719eca25889b1bd64beaa39c01313f53c561a5834d044a3c526f5cacd10c637aa3dbc6ff0f6e4b12a38c3c319063b9c533546f91463f82a1cc8af0efa50e2a25c34726ce512aa36cb850a393f2e00c801b06892cee2b385be83d30cbc1208a6480d307a403488b9167621c20f4c06902762b1c56d83c316162bf45979333166e153c44f87d7100e201462c8fcb15da07a46418a7e83d318fc0f486f4a8d714dc4f885d519b5207e2be8571103d01a609d8ac728be01a28a7ceef28d2453c5b154698f6251961168714a7d71f749f5406982762b1c1a38068a4fb013493e506d813e41b2896c3e9225945ee3e3917a9c071ffc7018705222a30c444886bf28c9315645c911b18aa2dfaa33c7ff114a224435287050d5e224c0e4946580ce1d6404483070f564b142b18fdca50b0dc4086810b25093b1689b8ec499c73c1c671543f804250fa7a1cf4300ed4d3e2e39398a4fb18e49a752678076499a063cceb018d112e2c5844aa0db008483642b38e120aca910cd47244140ce819927ca25b01c4896464580ea191283bc1c920ed497e00d925ea167006c859509d80264272119c84d046551862e28ceaa357201c8d542eb865e0baa738ce711b294aae0b792aaa3eb0cf48fa520585d248128c5c5cb23153cf62e28f3c9ec71bf47b152538bea494a966c45518753aa63868ea8881f0e5420747c38e061f0a2a7c6a522a914c62a78530a593163496652758d5649d251ec6fd14790eae1d592c8a70306dc9c04f9b86763e6a8b8c1b722e13f4623e8fd0a8bf21a41778b36a8af2d8c46f8b4304be2312a28c6890fed29961c18a64a87b20843698440a8170b2c1698ca50da6208a7b0c3fd1ec14ef6649821b08920f0c1a680db01a6283452389cd2056330c75d8b049987470c28e82250f5e3df446f87db198623127ccc09f0142110a75dc7bf1f3101a6034813b01662bf45908ab115b6402475d539d8d124d2e0ea86d884bf1f7412f873a9d770f0c3268a230dfe1efc703872c94472ccc1e18afd16162cbc52f8a2313ca2ca475d80d306994b565cf8f7ea0571f74007873a9d770f0c1a6834b045a089475d895d0f5e14724aec8df12ba231426989aa9c371f6c5a149ab88f217e4342853480d302cc4078bff0f7226ac5618ab9157e2aec55a8a9d15921a1c6fb85f9222213543f289fd146e26f470d8ac100d23e6270dc3ff2386000c0848f7c8fcb101c3f2888693572ffc3dc880f01664adc6f889ab1f3937c64348adc93573ec41e18c9317960d347af821b01a63e644348a2714c62cac1ffceef23863d1c28e413b8166089c70d89ab0276518c9a585cd0c56218432e91771a7631ec296413b8166089c70d89ab0b9a412c09d8e6b0c5e40ac1ff939d15862afc55b87d919421eb432e865f10f24b546f85391a7222b945658aa11f1a29ba9cec86920574e7405982271c3626ac09d904b1cd618bc7b3cac928322c8a09dc5cd1c3618ac30a861110c2197426f8d3b0a8640ac63d8f670276084c32f502b8dfe1efc8158d8d0182082c1a24e1ba09622c4a05887510e237445a98199033a216c33086f70c7a151c2de49ab844e4e749de8e1b016650ac9a4935713564d72a15c6ff0f7e1caca1e872c9c3702cca158e1b28a150ae9de939d044e02cca28945f285551469de939d10d251421ffc3ff15894ef69ce822701664ef4a31945701664ef4a308e1b8702386aa31c6ff0f7e1f343965461a73a2a04586904b28b72b74a20ccc915914ef69ce904b01664baca2d945f277a1bfc3df9440a77b4e7411380b320964baca2d945f277a2cc2a2fc3891c3537c630a8df10c3501b6261806ca8bb) (ReplayFast.packedGroup 6 0x209412c885100d237946da8a9b0642289c4f48aef19de20843e18a811d16077436793ad237e4bba3e1c3211042165467787ad0eea190c99b8ff50e561ccc29682e505b21f0c38091b50075237612c885100d22ac446e53ad88020c6422048dd91ba36d45594de59bca4e9e59a92a722a6221a46ecc5911b94e7e2d2939ea727298c51389e9166a3e949c948dd90a201a412c882511ba2ac46da943115dd4e7e7d2882091bb2ac49cf8c89193619c40ee80d904ee1c3c9a188dd025d4e7e6da8a80a72b2144461806891bb012c46e84a29d6f133475b5377891a14029a1c4d30e714c7e3b79010a61f1aec2118894904b0964428806915f2209498f8acd15ea36d4987531f8fb24c3e5588afe95fb081c13a4ab191363ba2412cde515f50966558937704b228cc4fc89b9155a2a945518aa9153e2aac5578ab31f5e1a1c8888afc84b32ac49bb825916562c9456a9295263e347212cd39515624ddc4128ad7159e2b7456989c1140228ec56c8f730d0e4c3c5439113110e34843d890090d0e17e426a8b63268609645a15343835e37da987c825159e2b5c5588ad915a64ddc56e868727c6328c9a152d78ce6287e0ec86d8904b4e545589377104a27345238a0d160e2c0c5868b090fb2287c8f8c5a519421ebc3d8907190420c64831868d0d162d0c96b8fa4a0c7418c36e4a1f956220945848b0726ee2c343ec9395143e2e3454649b18a864f844d84a1f96062c345708a1f16122c1c3ec907103b619cc1e786df194629cc39f93a6a0e32c0c586868b0d1a2c2458387d91eae283452389cd1f4a208440d86d30f62408c2038440943f2c245838db3161926c68d189fe904b4e549bb8a1f104a2c744d88a9504562cc434391111436277488990710fc21f7c38a87b110222904893c1d50db941c6190868716be221c4108cef080e1ec481149b1963a2cc434391111362169488986dd03aa418c3f087df14820c7c3d88cd6a0c7221c21b882093632c745748ca319c629ea412c85100d2230c50f939526ee2144034906913622fcc41286870fb244449498afc978f41c45174825a0d20e5432689e914c62a6c41286850d122f1c3ee8deaa0b347c45b14bc78642348441087ad0da64162412d069222220943ee87db1a42418ca34881116c64c3c36e4825a22234847ab87b1104926c69ca8a1f20d24ddc4d894550d0e1f648888b832526271457e49b1a72a287c834937710a2328c9cf86870fb244449498afd178e449c4d853a790321b3c644539f9502338e0829126943f4e549bb8ab1143e2a5c58f92a72222296c4f08b3522a634847688f470aaa156c4f14a1f95624ddc9ca8b1f254e444450f92a50bf1287e5589377254e2cb459a87e5143e278458f84f522a6221c3f18ca314fa07747408ff1079a338a9cacab126ee2bc457c8af515fe2bec3ec86871a3a2b329c0c40525094dde42880692683226c97dcda110e14bbe9ce902323c7035c2ef4ea1972e2e4472cc3f71cb135a6750834302ee35a28d5c4212546108c00a93769947190c3c08ca2a0af15249ca4ea1900e0afc8d5870b1b9715243d5472788421c9a57ec5f909aa444c3f28b5f11d6415c46f4ab190a201a4457916e942b3fcc46f497d8e1625f2418cc0b069509161228831153927c631e8a14848b0914418c8b120c1091609d86a51f6101a61228ac725de0bbc1228ac700d24bba0c1c7bf0f9a4e7ca314069848a01a45588183268220c444486ff0f7e368a418c24500d22ac40c1883128c50bfe15682a905fe09d20c1c24500d22ac457e924b16422c2c59489f10cf620c456d8ac70306501c54c418395b62b1c0c1837d199229fa0c1cb3315b62b1c59791e3199229fc0768b5303060134a108aec93e30914585806915622b1c9258b2f17062bb48308adb172229fca038a9925f61ae435d8dcb11123a8407180ed16a64cbc1d389f09d4301341be8ea1269a0d9c1f98f0f046a43642a192d31c4a49fc3314ea1909a0cfc19e8ea113e2052c2a493810cc54bee5c88a7f06fa2cbc4188b9114fe2e0c57691e3009a03b45a9818390f20d840c182ad01263db28f1d1e3067e0cf429b89f083070fcc0c18f0ea3c70d9c1b2823507e63c3ca358182a0231bfc8084c098b2a1b7a122c0691812091274ccb9114f130269ee8a9d1f6204ec35c86bb114e3a646048fd8848b01a41228ac32846288c556424580d2091454e8ab5027619ec8f98ac5289a288e44d906093cb226c715424580d2288c8f1824500d2279451193ad274d091603489e514463ec497d837f02763ab41228243230609d41528f6d06720d8c171884b216d4bee034813b14463ec4a0892fb10d2516c5404a23827619ec44d8a2320c22a92715c37f1c55288e8308a22a56f2e0c5654a23953e283c5418b9114d2218c5c18aa093cb51bc8f98fb080d301a44ae8ac713ca1a9497749e592ba2b1ca2f895d16162b1c5978a5f13ca01a433d8adb25de1ae435d8dcb05da288c40386ff0f7e4cbc15a922913e202b41fc901ca17f4e7c75d501da1fe0dbc2fc826114a9288e4ae8afd16422b1c56d80690c9a4bbc9e7867b2222288a6cfc7bf1655320e0b681a092bb01a44ae86a51f6a01a44ae86a50cf6320c55d904b068e22c4438887505d20fd40ce8d9f17062ada6cfc7ad11622b2431e8d9f0df62b142ca901c990701a44ae86a50d46)) (q (ReplayFast.packedGroup 6 0xec467f889b261d33fe1d8813b23461ad435c8cff0ed251d4a2f946aa8eb006c00984ed28df202c516546b8762468c09d86b91ad20054a2ac0650082349a67fc3b123461ae409d8cff28aa517e008842111364792a2dc381144133fe384834100264a8c4058cfea8ab0ec48d186b90276226ca26945388424792a26c01527531c1401f52d99016023c2708e9e84fb09f40fc51a382761c1409d83b1251e468c3ff8088a51f10847ca51a382760ec44048db0876304ec38283b09d132df48d14c118c7a195e458885a8763392415d43ab84de4a721cdc58d0b221d3a15dc3b102760e6c1d5801b06824a3c6c686570576072487943aba7520ec41d585d30b9a4e5c74443aba7520e6c1d581751822023271fc5f916110eae09d884f27520ec41d5939725f61b2442989b0898315a426043ab807e38fc71a88b1090621d41d586628577004c15d83bf173a0c3c3b484ed145938fe364923b1c690e6e1d8813b012e4a742c685910e9e1dac1cd8097012a213496c86571c7d50e65828b9714f150c65868b971501508e15c87bd0f4950662a3880117454ca604b8095085946ee2e985d5007d2e7671a8067173a1d421d8d1bb26520ec41a090cd058221e41de816f16a50ec69d483b10ba64b4c046904b08590ec642783b10cbd00fe01f80410ea9504600a801321f1022e400808aa80f2bfc5778ab31536322c59551bb8e0a04ea67fc75104da083c67f91baa65304ec3828b6b96d6213494587c50a8621e4994866096d7213c9008b6b27471f1c43c4e358eaa29743a742458b16161c3a7413b80d209143508e3502751be60dd86f8987f0d0c61f495d85ce092a122c06910a24e8c4ae8244a7c70cec41c53dd8c8244bc9d2c78710b54e8e034939791624bea9cac8b11dd14e4e03a856316f54e4639782e70e554d86049809520ad3a161c48e849c6b22c443a88711c8a0f948ed856716fa1bdc3788e350c8207d29a9c41b112901a603493530d6a4d0409d5353a0960ca299bc30d0f55285e4ec8a1714a623b287cc041007a186a4cec9fb132e26644ce90f9133d4c6e13a82aaa62b1df47ce4329844e0ca241cc83907790ed630a86110226137c9cb83b51bb53d9e1a08ffc9cb714ac29485650b7d0ca672d83291ece483a977c6ff030540861c090209ecf0ca409d867b20ed396e194813b0cf601a472d862b18324bbc83b8f669e3f0dc478f9334a5df1e047cec3892041396e1948e5b1f394ade38a87170f5a12349ff51f5a7222ada7cecf9d157d396e1948e5b027619ec83b8add166a2a046708aee9dab50645644e5b865204ec75f867b00d218bc1c49021225e3a1472d907716462cd457785a50dba07348f88b5310de03b476a51f1824e4ffa83bcff526ae36cc9ac4e5b9cb62b2485d8b3115fe2b7459189e9144e298c59a8aef15662cac83b87db0786112421d8f3322223e9283bcaef166a2c8c65087af089244445e793929cb742a472d8ff590d22ad272dd38526ae4d6443487d9137a27f451b8ab723e22b026d2cab702c62a12511c06505bd12062948481176125f643c856b23b51f06241865c865301a42e6832906763aac4be8c62865301a43e08af915f62bfc3ec8ff50652288a4cdc2e504991f3e18182aa8f831f040348e5b0f9e212c4cd81771e86301c1de93a31b49266e386870b1d26265c4cd89ee8f9f3fd42e6884f28a650943e783430682265c4cdc99b1a922e327fac62f0b9a26c46c6897d0e1a376c08981771e86185460393a32369396e0348e5b0651269e31592b286534bec03487c10b9a0ca4425870b0e1a269c3158ddb02ee3d0c8da8da507720afc35b842c9e87476c2a191a2934f01a43e083290e1a1c2c2e68051097a269c42b8ddb02ee301c2e08cf51fea185c30891b5038e0afc6a349a78e1a1c2c42585cd1e8605dc60385c11fea46d46d283b91406269c35b928105453fd68ed886f27993d0e6ed803f011e214c16f43298b9a213c1a089b110a6215c315805105fe280c12580710f8e4c6c19490e10a8e4e941554e5b871218bc2e688610f0226c46c6897d0e1a376c08981770c2e301c27749b18b9a0d041a18ddb0f9f15241d390c516a51f063e082598f7e4772034c25910a2392403447c18f9e1bfc3e0854313624b6432a47cf8f824f8212cc25923e61f3a511cb8d15151f3e12c8a2310a201a412c87cf10921c2c3868c629b6b39742164c6386760f8463193611cb6023c83b4c6398821f147a147cf98c6214403482591b6a0b0400b833b07c238348fa83bd02de2d4c4b793150f9d36d6428806904b20cec1f08ff501320d8c1c080f7109e25f46da8c0ca0ef02342164ff586763fd412482e7262a396a7fac3e106760dfc11f836526a6310407b87c51e8630342e98db5a5a641dc2164c6390a201a43e18258908f16d442347cb8f9637d2558d1a313dd26c637f87c10a8634c23e1c7bf188109663e1825910a201a43df8e69074e26c48ed47c384b2214403487c315622b5c428806918c61f5c37f87bf0f46150c8ee4c63963a36d459848dd887611041e086d518c621e23e1c85100d2096446e87c29bcb0f3481148dd8fae1bfc3df88dd0f461e9497882b905822dea3e1c25910a201a43e18de4898b1eac96c84c49bcb2b4c5588add0d0e4adc46ec7bf0dfe1dd4412d3370e551f0e9ca885100d209645588c5911ba) (ReplayFast.packedGroup 6 0x5e62e38c67174e197c11c823b096212d4246817902de24e40cc89e710f21eb430f918082f301dc502817896a308ec25884a7096a171c70c87050ffe2d449618b9d20fa42e2633d4870d6a08ec11c84a718ce12d435d86b9091a171c1778d9b1b9e490c1c7926d0bda146c8c788070f9e029ca4080a4a4db443489d8dfea31f129c25a848d231e488c88b9483172d463e047918f265d490e35a82391b9e366c177823b096a1234093918f8f5a46063898dfe9b9f08ec2538c670d761ae435a863912722d4c438812711124304997803a98cf1aec35c87050ffe42e49c88dcf0a12319a161c38f054908e6161823b0b8e2d4429b865d0cbe150c69d926d19d64edc9d0904121b601dc06592b5231e42d495d808d1c321c3419e8239056e02cc279929f0432149c14991812781463e0ba92430836463a95ac0931ad205e2936c2c31c5208ea8fbc77923ed0b0e35a823b0b8e4fa486d86391b364cac2a182c3276e2d4c9e042c381960bbc33d82c293db02ec08142c3858627b495a934693db2aa45348aa513da2a7a6cdcd9b25f548863529496a4070cfc1b24e7d870639f2714c5c71c523f528bac23d22e9463e1d49223222e27b405251678dfa213a8a8c8150885319e4198c66a0af4f047879166a063155c2a886d69ecb1db413592d90e121d4274dc4e1091537fe8ec94389453374443c48338e0e1c24047472f8eda0a922f5c41d100e225a11dc72f0bd6171c11d8a2901663aac2e38cdb10650a0e082909b050505ce0b986649bd32484764423b945208ea6f3c5370cbe13bc0df82509a4b16949ba901b0e763d5c39c82f111be132c4754ca98e7a2cfc6a6423b8bd61cbc05985c70cbe2e9c32e88330a8605a466d817300ee2d4c386887904760f0417082e520a2213c86d85e9042203d40a2926d054e442a514c72f1437480c502c7c725a120ce2e390b5264212dc10e8eba8e5f0bbc9e785c70e5e3c94438887516a606640cf866320a2436a397c6a51d7e521c35a85eb0d761ae433d85c70bb221f432688891b361cbc9cc848d140a4144419932b24e2192450d8ae70e264adc3d6821b0f46212c692931c94374f245c189cd141a2c0c567922316122c1468882ed0b4a1c4c95b88f109fa1b7416984cb195120ce50d8a5715ae2ba45838b1d165a029c1768832940b4ecca3148338b4a344427e8fff0dba13240ea88d112ea263c33c87eb20611cbe6cd86a50d761ae435a867b0bd6521c41985430e5e19249f4903914521bfc73493b31247067c679472fa90e17ac33d86b50d721aec35288891b3620cc2a185490b8e047c502872f091a414437f8e690f7e4ecc39683c10436248c1a58aa08e5f171c86d80e501de2d4c03b8f650e5d28162ec8ad7155a2b0c6f3848d256920ce93886490bb2171c99590db091a047c6f38de915d6281451f8acb15c22b945508ab713460f0c1768f61069a410c7e480df11ee23ac3ed88329bd317642e3932b21b6123408f8de712474f2463e8b8316062b3c5848abb154a331c2d2844907f20f0c4914de79436295c56b8ae9160e2c745968aad1586029c2d283c305da34447b0834d031e13f47e484c91bcd366e444888d0d76171c6b493af1ece5224081884f2516366c3e287a7231e198a11dc70304761cb2679cc0100ee21e4172872c974f22846f449f783aa3e924cfc0f106d51cbe4ca89f7256a267a38fcf5b10e917ae2f5872f0d6a1c7c70c87050b8e2d4432f92bb03824ecc5ce471f8bd61ad439785c70e3d1cbe3ff87050d6a4a3c6798b73244117ae2e385eb0d4a2f945a885371c32070427680671a4d17ae2f590570e5e386429b87ff0e0a171c5a892bb09da4ecc3a7472f8b8e2e1c3ff870520ae1ae435d872f1d3613b485c93b30176436a2f5d0570b8e17ac38fd321257638622f5c7ff0e0a415ca4386b90d764e4438f91510ff237fc2f58ba69bff1ffc3828dff0a9213b46938067060a445441787a49bff1c148d18ea7060e445238fc6b90d761c143ff939120ae521c6ff871f1c6937fe276847b1bfe4fa2a4bc89f1bd117ae02985c700321c1c6c88e9f2656198c23d85eb02f249fc9cc838d0c9206540a5515191564542397c6b90d7651d437e872f095e2e9aa4ad36506dd524e5f18ad2a867158c43c4dff8b8e4b2423d84831bfd4e4635c86bb01110f7607583dca69f0d04081524f95522abc66b8aa09b0b079c6c2472f8d4a1aec35c94870dfa4e443978ba71c6a4d3c1239489174a09ac9274e4591423912a02d43314d5415e2e38b870ffe1c147b38d69068650146e7948920ad2e9e35c86bb174d0f7619d84f107ba0b641de54919136217aa47c1dd14f13c4e4518f12a91b226c449548b83ba29aa860d0c11cb53f562e38fd4a9131ae435d8014a90f226ca3d54058b8e1ae4402854719e619943859404a90b07e40cd85eca9071e5484549e78b8e279c5f254819f9a283c8454a238032006c1a28ea48f9f288c52e87ce96cf4ba4212806716cd51fe07285eea32718ec2e39192a8fb18dc60c547ba5f6371aa3cd0510f4e51de82887210f5551ae31d912e8017002c9f44fa38b8e3e8c43a800b221a17c2959c63725652f063ba8bc0a8bf1f5c62c530f9a96029a8aec80322b92e9e2768e3489732e9c798824700ea12e26c8c245090638d2260c13b0982049a5f0cbe11b21468e40187aa99ff)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e5c1b8810d0d7221342e992d30bf208642768685043613d47b288ef1516235c19093d48d73202c7ca830b10661d648ac928f012e031c32e848313f613b47b28f630d8a373a35ac75d0dfa38d21ffcd110bba432481885df0bf617e45c88fc90db2043426a8187149227dc12f8f028193032435c86bb0f4e029c1d480c70d721aec9cd86b52446004ca44801112f62524018867b19b600749258fd9201217ec2fc810b09aa134c50a80a525120ffc8394a15818e4e6c9258fd9250a402443e864d20f2100450a4cdb818e1ae435d939b0d6a488c0099489002225ec4a480310cf617ec2fc8cdb014a4a245aa90731fb240244fb4cdba9121aec35c80110026031c9cd897b12921ad4911867b0bf617e426a84d30062444483c908b13ee41cc37f87bf1dd221e48ed88890cb527de08584d509a604345a58eef19b61f7439d47a781921e9a47cc0651a4d1e9ea4486bb0d721966008801328a90f26382876b22b9032617780c8873b17e42698bbf0bf6336c47c416d9dbe2bc2064d3cf07923c2c1ce884910961bfc385870d011e19ec35a929305da03245698acf1402270456c8ad715aa17e468585fa8193193443e867b0d6a0bb46b49293203602b46cd803901922c1c4e68b0316122c1488883f9141e0dc45f1933f04c21cdc4fb8f5719864db48c084750f622d5a064c0390c9a21f433d86b505da35a4949901b015a201c5f985fb23e203ec8888e3f178e19ec64383f901c603240aa865902da2d4c43c87a707820abc1d04e3f8bf600e45e38b2d155a0fe40868cad17c5366e326887d0cf61ad41768d692526406c71f85f9160e27345068b03160a0fe4507837117c61ce48888d53267e0984661918a873b3c2c1e4839c906b1efc85f439d8cf635a435a9293100e0bb443e864d2036463c01c8d9b15a62b3c4e08ad915ae17ec5c8810b021a13542698a55167e0e740c18ad51b463bbc5a9818119b50e765a189c1153e4a14804839d149208147f888349b37463c326887d0cf61ad41768d692526406c6cd89e116122cb49b2944a9b3700e4326887d0cf61ad41768d692526406c4038d9b160e2734581911107f2283c1b78371267e098439b89f719862a940c18b051b461eb48c04cc395c227341e1834b069a11249de80af19861de45824d9b8072193443e867b0d6a0bb46b4929320362fcc8f88bc70cf644442fd8bf30072201c6b482ed07f20dbc085810d195a2ab40c18b251b463bbc3d68c831b361674910c57b103132b601c83c31fe6405c00f8cad1ef947c601c8bc71639463e326887d0cf61ad41768d692526406c71f85f9160e27345068b03159e0fe4507836f2222098487a8aa503062c1439c918b9b52460638a87131ede40c491550f587f211247f98f7d0fb61ce280dc9fd15862aec2fc85fb09aa4e0a785cd690d6a031c1e482ed0cf62bc457c8edf9572290c4e4936706de0dc4130810b021a50721e4d3cf079138c66378d2687933c2c35a8d690cf60f245628e3f0986349c127949487931c1435a88071ad20bb433d83c906160c1c69390e1098606042fc8e3116063b7c56743c98d6a201c6b482ed0cf644541e48b03159e2aec8888edf8d6a28344e687050d720fe41b7824f1a4e1d4476f84c3160a354c570876d0a1e39c454691f1064229343d688231e67327c1e2902287931c144038d6905da1aec35c867b17e617ec2fc9069098628b4693933d25a6093c18290e10f4a1eac0c087bf10de152432c884f217202ec19f8c670342073436e8f33156a2a1c54f810d0792408a799cbe3150a4b948954f0b818e35a455c8f3309863c2a799cd27049e4d9c1b74f0b818e1ad48618af09dbf1efc7b183a709d9342e5df8eef19b619cc68585de9ce32a947738a8c9c6317e455d4dcf959a2ae457b8aa31dce2a2a4fbd1110b4a3ccc80d84cb13ed23e65c8810d02162d0c47c894d01ba178481884a29b3717ec085810d172241a42fc8b4311de23e44ab80dd09b243242f04cdb89a60434085945714aa1ec4111c2230e29320e2d284c919ae27de4fb86dc98cf524c55f4bc789aa134c83c4a1591e623a4042939d035e19c450a4ba78eda3f9a5a8caeb14cf2e3c59349e7a6d62bea4e7c093012e38643828b9c906f20dc17e87a48a370a9c127873a847704b451540c7a79e031a11cc04d1e150846211889882f30134153411b978e28ca063d221047608e425880c7023605e400b85c719b6084208dc0c7047608e425885c70d6a1ae435d8179067e03ac00888072316046c064865902da01dc76f82e905ce34a2108c0eb04760bbc9e08f0f231607ec6418b5282f3031c11d82390962129c2e393c11d5627aa063c179018e005c11d8239096a1234a4385c70cbe2e9c66d8e71231643d406280b9170e40e430f851b042105e635c80c70d7600444038d690d6a19ec00b82390476521c177918b02f212d424691810f5a21e409383c10422273c28d834d019640e24e7caaf155229a44e78a9e8a0f2afc5358cab156908461c791810f5a21e41e091a905fe279a0bcc23b0b8e1c145c380bb2072141c28c874e818f521c11d8239096a319c5a884b1094e12342e3865f174e05e40ba8169011a02cc03b8b530e1a21e41e082e105ca213c10880c71fda0e3c2f682a50c3e279e8858d93069637fc99f822b14ce332454340c78b8e197c5128e31018d) (ReplayFast.packedGroup 6 0x3aac1058c7d0292284c63e82ed1bd2280451d8ad5153e0dc45c9871328d2147424f8b61020e32c26f4cc7d138e17341768097141e0dbc1b8803701f6094430a84c309de43d428982a71505284e5278a128293082c72592ad06e2482c15280fb0292185263dc0c9012e35a43fe82ef100e0ac405982b5063a38041fb830b060214dc4e785cd018e2afc6f48bc7103e25e497b8d3b0a8631ec79f91bd04a13cfe55a8ac30b9a02cc26184ef0e7a096c5428eb50c2a14b407d811300863cfc5354eb58c5a144c15593c1071d37a65608093012e1c3499787ad0e2a2e3c4278eab04364b9455b920b054a01341c749cf8b9a031c0598af915ee2e4c545837101f6094430a84ef0c5a143428982ab054e0e3c35dc21b256d0c7606487fd056235a405982b5018e201c177831d15e22c0c5848abb159e2c1458383f906e20dbc4e792d3019235a43fe831d100e031c15880b3056a2bc45818b0915760bbc5678b05160e0fe41b8836f139e2f1c35d8b93151a45f4180881f12f24bdc6618ae10b4a354c24e8505175a1cdc021821b0a35330e63d8d3b10663ad4291481f900e2264183881e978f14dc04749cf87f22e4c5468a0d148e27341768093012e1c348f6932f21c21eb40c087130e2a2e3c24f8f6f198637a447146bb812e1aec27942b181921ff440382ef1ad20c7417680c70c9a3e5438289cf07ee0c2c18385370eb243843d28a15011e130c0c087ad0f7e07fc5e385cd09ce3aac32f815505622d4457d42b198fa3ccc7dd82b115a62b2c6a98ad48563271c1638a131fd6406c1e1844907423df481182b1088a24cc36b867111cd406e5508d531555284e5098b1b0d3e2aa27ddca4315ea2b3457b8adf26d62a8c66b8ec70a0650fc64b4f3395722afc5608d53156d2f1e1768097139a28345818b0915762b3c276876d151a28741908f331b59259655f83f915a51f5603a87d523b91e9e4c687e8873b2fcc88788df05aa0b4438a431d81920c746b480b3056a03243fe8bc7073a0bbc56c439d863a1e9c6b480c90ffa41a45f98bc705da193440382ef15ae2ad45698a3b15aa50847778bbf1f760d1c44c83f7073a1a24468896506e21a242fb810b0e7a26ac5a5439da0d22fcc1ce867307fd3eee51d8bf3153e453c5a1927b1f7532b648f822e978f0c740648d6901662f1c15ac093012e201c37f87bf1cbe4cbc15a922926e64b4c32f4bc78f4e0c746b482ed10fa19345f990691e162f1c52d8b2d158a2f8c7bc86b90bf12f1e6b48bc70146028483a8a3710460fe46d44bc78c9a0bb418e87a71ad20324059887d1e1632b47b2906917e62f1c3448685010a23a47bcc68507f241e40028f029357125c4d54bc78c9a21f417685f5063a1e9c8348bf3178d3d968348a5715862c9477783f919922f8c1b88a7b049e04340858f030bf238fc2ce84c90af63cac4108ae9152a0c4c026837d055538fe5f98e3f16853c2e8348bf3163a293c55f91f10bf217f45df93fa995b2fcc5dc8cad1eca3c2c04f8a33192e28da785c6850d1241a45f98085168623a47bc8f0b15553de67af8c9328163df41308be29ecb41a42fa9293178f17e45e3901a995b41a45f98a4f157e2c6c55491f11ebe0fe439c869f10264fda5dcca57163a2b0c55683f917c643fc7af8bb91e0632b42fc4f0b87f23c2a66dc0c911311e9e06387c101921e9c3fec7fd16891e9e6b4831d019202cc3d380c71572518c75d8aa3199b086c6494b67a68641e23d3c0c7063a35a455c80c9016610c457a87a70d0a290c1768a090d1223bc46b8af9139217d4049809715ee201ca2e9367141e332483c8be32596011c2398ccd049e13cc56f804d10662264180830716ce4bdc15387ab06fa1f1c106824a906734ec92647a7818e1e9c3e0c2ef15991e9e6b4831d018e2be42fa82ed086205b235cc4d309aa437a18ec5f505da025c064887d0e6a3e544058d7722b20c2c18386b919b627dc3d38ad515a628ec50089c115b23bbc69384c309da17e43448685010a2d0c4c687eb0e0a273c3d290e10eda1eb40c08a8710360c745b147a7901603247ca830b251e336c35c8d770f8220cc3d34f0b9dde38fa419c6850d12025c2fa880b061627dc1fb82ed0c9a20cc0568f029c7f451c71f4f038d0a1a245f99069228e271c4728b4311d6243c0b08d0b06de0b1c6648edf11bd0b1e1e2843b058e0e8276fc8e511fa018433885df1f4203741008c929c7f271c7d28b63078a10ea685cac515823bbc5b1940b1b6d20ce04b85f510160c2c1fb873505da024c419808f0eb207fca3a84c309ea17f41938d0a9b370f145b14d0b806a042c0829147138e02145a188ef1256235c024836f04ca0c6c7a78fa099b71c1c35d87588f4f03247ca830b0f4d1f062fa80c91f2a0c1c18583f7101635dc58f8371021a349c26185f90f8228562ea8705103f4ed487047c181923e541858d27149e284c183880b0e6a0bb404b887d10661aec2768f6515221e9419087ad103e38cc40d46bb8ba61f0235cc5f501923e54183830b07ee45646bb880b0e6a031c176809710fa290c5048af515f62b3435c801913ee2bdc35d87a70d121a14477808506de24a44c6908f04ca1fac67749f78dfa479a3d3c5f90d8b130c69346bb8f5a3de235cc0c722b22b347ca8d7715f6282452185f5060e0c2c1fb880b05da025c41987590986)) (q (ReplayFast.packedGroup 6 0x56405990fb17cd02ce0b680c9007238043eb82ef029202cc2e681590986060c26f8253042217349868eab0f3605cc87c4253822a4512108c2110e72311495642118e722b0a0c1c16d007203240a485cd1bce05620b6c0c9029200e42e68159176e38620acc011282102ce2e692010f8e0ae41f191b516b602cc70890f88167108c951801521f1022641885dc8107083c13740398192022401c880505de503201cc03901122aec064808325121bfc5678be3049e056405981831d76333455241598ffe14dc4fb4083811200e455d81492446068c0638af101922ffc5848b03141a291c4e68b05010602cc583816d07ee107c29b9103159e13cc5f1815915c2330c95f416d80722c1406480891606052491180c717fe2c240418b0701662aec0d18af1141a291c4e682ef159e0fe45f19103049e14dc279815915c24ef46618aa5113205b44248ff682db4c3442685d513fe08d410c8661055e1e4c0aa8ce9074105666a9849d0e6e4d6c692408397fe2c2455d8a0d139a38643ff870507ee107c29b8acf17c6093c3ac875109da1db47388a8d143a0c8412b83c50ffa208c3d68da2807303245ff8089018e05240b687ff016600e494486ff0f7e060c75d942b0e56086c25484b3042239a410e83c10baa0d2c0468237221500e617780c917fe05b43ff808904a600e405987d710fa19345f9872728a211e40418a3b15b22b5c56a86031a124d0c39d8263167e3bbc0ac408397e61c9c23c945107f22f8c4e3914711ba2cb45928eef0f3a020c12e853505691e765968f65177114d65f9850d0a6a1ec47944479a8a228dc5618ab50c064d0c40f8d4e84a7031c3ff87d71392290c5048ab915f21ce426a8b670f8105b604481490192336c29b816d04a602cc27984790dfe2e6a23cc0c701922ffc04480b305de052421292bf07ee21f4326872708f22b6456b8ad528422b2c5c98cc3150d11e6326887d018e022406482ef17fe1c9c0a4842510662fcc01c80b3257e14bc0d1853707ee451c4e3847906de23743ce483390922eda3cec149084a068c5968bf30c9a0ad40ff825d27722ee2393c79d163911e655f8ac3158a2b0430194211dde3e9455b8cc310662a1402193d884a702240a4870504a61efc5cd93b327ad094e0b680c919b60bbc0a48089084a06ec6b8853707ee1c140d182ef08f22b4c56a836f18d628ec4e08a0106de0dc45cb824f021629b43ac84c309da144428a85f90eda05343428a870196094c12b90dd0bc111e63828d75138e451c38280c905de2ffc32684790e4e2f8c1b8824f02161d6426184ed0bf21db47818e3904ae393c2208a9713571b4c4104727834619347188ac11dde2b144e38039228e2fcc26184ed0bf217f46a9876d0d0a04140858a851f4a3c0c685905a88f32fcc55f8b1f18ce33241278a770eb213b428885150eda053454880cb143a177c2f083c5288d05b60648cdb05de05240448425257e14bc0d1853707ee2ffc06389c914862bd45668ab9135602cc2798af917c60dc4965826304c2042c0b68a550d0a2cfc23c848d13ea1c9a4d5c425037635c438289ab0f7e4f7c9d98b9a93571c140638ab9159a51745f1824f0eb21d4427685110a2a1db40a68dcf01da2d4c6d148dd8c062fcc40f836f16ce098c39b8f790bf1080e9728202903f0fe42008dea8f3b2b4c4b2881f1e150ad65f98a57163a2b5c5618b2d188a2c948a38eef056a1e7424b85dd08f223742678fa48f3b0dc408588cd063a243c0b082c68e4f2bdc661849115bd0846a41908b2736004400983a9014e029400e8949006225ec8a38cc917c60dc4301945104c6042c5b38edf056902260a480c9098a022491184230421131640284c4842300ac44c922326c205d48798b6b011a1e7461f4089842220143eb80c9029202241ca887d0c9a00e439384231356029a393c0c9029202241ca887d0c9a1c9c50989ab8752004400a80130c0651444bd873b04c637aa393c0a726c205d487991ff169a0232108c0c9042222648668e6884230324108872702922fcc01c839510fa193444c83f7139e13148d583a92546004400a8eef0c0625ec4748d4f12c6134c4d549cf8422022426280a68e4f052406480c7139e2014393939b14274d840ba90f31b2a02324e7c0c90292031c108939b098b151c5d192da811338643ff87050846224404485472832505c262497995fa299218ec8e311be232c18e810b2135207e131836e8ffb2f5c709460389aa180a35dc26308020dba286d07517e6206c40c914d1f490c7647588c50216272a15ac3f91c9e365c71f4039807200d42fe8a0c85633dbc38a41498192031c0a4813b101636c2128c6fd1f0105266b4809701921ff440382ef056202cc15a831d0b9a38041fb830b060214dc0a48b2d164e2e4c54b837101f6094430a84ef0a26143431682a70d764a6a0a4cc7b0192025c6b482ef100e0ac405982b5063a38041fb830b060214dc4e785cd02922f1c40f897925ee150c65885cd019202cc5098a9517262a1c1b880fb04a23ad430a4cb1818e33d4735864b0226094254ac5cd141e0dc407d82510c2a13bc75a862d152651c49e08a829427173458e8ad706e203ec128861509de3ad43168a9517da29ea0a4c0c9100e380429b830706020c2c1fb85cd01660ad41778093012e19340ff870d265e43843d68181109e) (ReplayFast.packedGroup 6 0x44615582a9065e092a071c077180237d201ec52b022201dc01e8383009a1db46e18359178e13740718b5509c212942934111807a1db411f403d8a56044431686390c7e190c01e8383009a160c09a85190a2205f45dc807701c605041758bb7264a04e20bec3eb070605f447092b9067e2d54a19897882fb0fac1c180e302822edc5aa817d0656119c18783070e1643820bec0e3176e2d540a0850907d60e0c13a85390d921b043618c5106c60a8c0be884b109a072c2298ef88d871b2404a880d00ea0a64233841916a6150410b453981c62edc5aa83eb002a14e44bc86c31cc925e6425884d09151b0e1f5835d269904d629581110c720e0c0268135065e0cac03b84dd01c62edc5aa8bc7094a340c29384850d86213a364c8a1083e11aa361c35d05fd13761f5803d070601344708e2525720cfc0f384dd16a904d62958383009a0aac36188e10a1e212c09a46c394ca08d41c1804d05560fac088814100ce09d22d6c0e316a9160e1f583830666433a26ec4a5002a13745cd452b807a0e0c07681ed1c49143e1c1804d12f20aaa11fc23f065e299227bc5cf0c2d121e361802b0d910446088803d009a0e0c0a780e301e2143c5db8b55090e121466a804d070600f40a780e301e2143c5db8b551cfa079c26e80150656121c24182a3061a0c143d54111809a0e0c01e814f01c603c42878bb716aa0fac4d0811100ee08fc175929110960cbc532876d04ea04d6186830521c1044625285290a4a1dfc2d68b3b10f100f609a811128c2044c08a850f176e00f426f85cf21a604d429584f70f02142408894610a1e044c5db803d09be308c1f58115009a160c6a386c7065622e49f24583812e160c13a852505d6129403b450f870603b4098c1ed1cc504461c1811101e246c46754111826a0e0c02681111fae04740988b5a8a1300ac003411189ee14ac09a8383009a025408881e71cc603b45e885090a1e13cc24181c502722d4c2b54bd1838a04e45db9355094a14945e3c567239d2ede11a833d07d64a4227bc52b026a0e0c0268bb7012a04540f3944909ee2f1c00d8bd0978f04d41c18bb703ce398c07681150a56013404a919105fe08fc1b080770ace21e25dbc13507062f9c5e38bb71a8e138c5fe4bb7826a2f1c2958383009a0cac53282ab046a2edc08984df0c1a183c87c4be78a5604d41c1804d01e2038c076813117fe4d545f3852909be04725ffc01b046a460c63f8013023a138c5d84be7a6aa12941f38077065e2f9a295c135070601343b68dc306b22ffc6a384e5178e14ac29480f101c64d542c284a9090230b408e4bff8eda0e0c0268dc3026a04440e281e7011a398c27080ed0a5614a42b2813987ce503c03b4135826a02541f58138826b0e0c09a862d17fb2d6c08e435984d60cac1554139826a0d643b68383009a370c09c836b00ce351c08881c5011a485c23384e105121d525cdc5ad0a4d0d661ac8383026a18b409c83eb11422e6a1ffc67d07fd01b6333867d00d92e6e235841f240604721acc383026a0d641f5836a86b30e0c09a8b9b06b22ff25cdc84b11c10d6611a8b9b007a18b409a8383009a0fac470884d023a07146c2829906b249aa5cdc13517352ff6316927f047e04d409c83e7034201da5f3d31b00cf025c049832b0556019c2334bc787060134731852b0a5207b42b28bb987ce496403b4359870601341ac811309c6137c08a803d1902351a1acc383009a0d641558a65040e2ede13a809701262eda1acc33306560d6422e92b917720cfc19d8041090613744068ec286b30e0c0268bb9067e0cf417f811d06b207140f3846a97730e0c4704bb789e6006408e4b9b87062d6e19f88e0969b1bf43af872a80db17742eb86d7091a01b257ec21b0e2d2a5643885670df527be2e485cb13dd2a4607983810c7646bc0a94a8d8d9a29165868a139dc22e0a506c8b110e128261c48f6a940327fc7b5813a93ff0e144ff837f071228024ffc37f07122c644ff8657164528065598add15022bfc1d89443159127fe5598a811e462bfa4e7ced511664c2c6e3813b15fe2ff4a12483395ba2a04419944123e62cd454083e1076221e44e789f506fe2fb454d49f586760d948c280f305ce01da4e7c3e111bb1f1443c483387ee42ec60683e1106305bc8ea481f84ca249c49588c7010a1a1426785f88f831bfc3df942b0f82163c3a2880d12364d7a3e0c6ff0f461e94241891b25e21d843988209142248ec2e892688f7b08544258a450f4a158c3d5479d80562af23cdc6110c2e1af435f80c1007a351c4038a448e4f452c4ef819f18011a962f381971fda2d4c9ff469f916a45a22acd10f0699153ea288b0c82af06a480140c995fe429c595402b80561a940648c2b02ad060e3de8e91107d055e064802b0d4a060c44a81570a9e270c052454f886200ac3528183112a156421281578056153c0ab92be8ab33684866887a8a6f00546ae4535a29a01bc40c44c59c2e1cea037c55900dd11e63b090b6856b16546d642539eba1a7a108c32104ae40d4220418380561a942a7830f112905ce97c8e5682db202c44841498dfa49a2064c89f0055031e8e190091dde180ca2888ec81671dac6734039890613b2015c0c7005604ec06487ff1b6100ae05980390292301c01584c505de43aa059c0c9029200e42e68159176e032401c85cd0292))) (q (q (ReplayFast.packedGroup 6 0x196601692330d9a121c39a80150026004443388691322265450d813a83f300b4911801300220054113801d03f2029c32c89f3246519660fc80a7005a488c0158d5f1e0907e625c81f9246512e600a865883f3004c00a801103f227ec38288670206315c4c841f98026004400a8227003a169401692230bb236bc4c8802b0762384a016c0130022005402080651bd207e431784b9005a37d435a876b133a2f8419d8d271c274de44ca4df583f2189c1d48013002a00446f489fb02763c14333862f222e18ac4d18227003a35f4052885996aa3802016c4b903f2189c1d4862f222e18ac4d18013002a00446f489fb044e0074612813b1e0a199c6be802d014912e60fc86270752004c0088015044e007431589a30b4a18bc88b8de913f6216425c80a503ba309409d8f050cce1b7a612c0110026513225cc1f910b218bc3158011002600546f4838506f612e44ce41f983f252446fa41f99bea226c0098015002201046a386191bea1aac1d48ddb0b9a3c146f489fb0cce07e4897837f222e32247ec41f98026005400880411a8e18646fa86ab044e007461280a51bb617346f4884d00763f341908e131fb20e2c70b81f90299385e07c819f10e907e60e681f922e2325c220819d218e2652709cc25014a004c00880150082351c30c8df50d560ea46ed85cd1e0a37a44fd86670cf6347c67d9116984b005400880131bb617347828de913f601046a386191bea1aac1d488a71c82309488b8e019e463f626fac013002200549198ddb0b9a465225cc6ff097137ae3b18f509bd318842e28dda99a316cc7514a65848641ca393c0150022004c9198869132a10b4433928b132116d625a808d0122023c2da90370c623c142f9872712fb219c91945b5896a010401d897d0ee229943e485290a4e212431c85b519a217c24bec6ff12f9334643c93c1221925f6048808d011e12d44be807300ea1f4c0718cd10e621de40538fcd048e379e5aa8c41014a283c4ca497d812212d4020803b0b7e499c29386370ebe14242a587bf0e6225f4a1d45338a66194a6f2c071057243826e7c8b71ced372e8e989949b87173487c4da1802a004c0088999005648cc05284050cf636844fd937b110e352401592330cf644947778405110e393c8888013002a00444bd8949006214dc3dc8c411fb23fcc46f8b631e8e249449b87130e2a423c6908265064a302c3f18c9f1efd368600a8013002202943668487005648cc202864d12f6252433d85d91b42188c88b81dd19f6110421e8ff1032219e41668fce9b43121c2e68011002a004c0208d470c2d366e0159233014a10149bd88870fae397c12c4d95a45a372a6c2cc9f275a37942214d75880a0dc444380fb0cf638ec39c4d698c4a139c30c4bb1967e1cf2240c4e71762120400d847f1d3e1d545a7830d1df9183e30781c71c6935765778aa10bb21b3453791f507623c8c5714d5390ce2caa08bc33d18ee48ec08b4d4fa14a1d52692c84b07be13c452c87970779342ea278aba9a07032c07885df15fd33de6af8b0c95630e9c5584cdb949600ac5314cd58c6640e2661c867162132c61e38d9a99033f743d14bff95a629dc6648abe807f21242e985d5007e09a478e4bfd90ce29d25e3ce0f15fd2ee658c8ba990d22af2514d0a9164526c61de83b703821b9a207d0bb081e4cd23a5ce971601142e2028ad08497103c1b74117838e184207ac9b114523e745fe889b0c422184458850b022e01445ed88b3177217148b98dd320a22ffc125828b08f613ac25d807300ea03d467b80bb0d8e024c19c874b054d0a2e2e28617178e1842125c28b049612ec8d28e66849701cc03a80f5002e092a4d8ca290c4217148b984b7095e374c75d8241046e01dc0748dda934308dc75d450ba2e628a47ce862117b62ff45dc850b17a22ecc271889b175222c44d886c7038610a425884a711662684635d1db0d920ee24d0cba90cf626845e849b18cf62f4425888b11166226c31090390d6e3fb44d889a1a0ee2cd45918ab3159242ec4d049b19362476c8c688390859142e5148f9d0c422f6c5e884a717fa22cc5dc85c518ce47f42858c6b00e2374c9aa90cb01260ce49058ffc98d7319c67b86210b8a03d42f64c678c4217145e3c1c7178d30fe56e8cc715912f463108bd1176d28a65fe8777187e494c45986210b8a319c8b98dd301de039403b85690956376c7b38a2898cf226c45886210b8a31ac30b8611022604546334c7fa2a60dc2633c07116a6319c63dc12727d1319e0388b531da61b1c2c4917b18cd31ae03a907d22e531167728c4498cf1714511932d1bb5311677f8ac8987f45cc3b5878117a32f445f34c07a67601da5ffcff920712f9e31085c517cd2ff631085c525663d14a35876b176e2f445f3d08917512f4631085c5178e02540e38c4723f92f1e86585ec97731df44578f44976f17142f44117a2862f2469c80b7022e40e43638edb0b220a4c9094b9b8c76172ca3f4b5b8f5e467a5a3c6330cad29963e48d5a93432b741e18f8d2542328c54046c986864d3a361c21b06a1160e26384cb168d14e63358a1e8a5711d426b45158e2a206c84782cb04f248aa26ed06110f20fac46044a5a1562c3a18ac84d0b9e39ec1b142eb95562c447918b1a847f145402941d78ed621720bec43b087a0c540eb413993164cda09ac5e115fd) (ReplayFast.packedGroup 6 0x25240188d4700ca0dbc1b88e39015e04846939117014e052c130837d1fb23fcc19741f7828248cc2ef80cb002600540088159008225ec4a4803100ca06340fb836f06e206c40578d27014e098c130832f9f4215e45de42d9a446184c1d441f7878205049198159000e029400a83cd059a3f647cd844125be445c0ee914b075105660a0923303ee488c1fb8007014a004c00a80110082351c8fd83a9065e0b644fd846917de2ecc0ac9117134619ec0ee8c4b068b475c29b42d9800e02940a09233065e07dc91183f723f600ac16c8015002600441d48f05129200c47ae8667068a10d421986d90dbe19ec6c2806b0a6d0d160a0923300563c1419781f724460fdc8fd82d90752199c2ee848d0bbe0054009801112f600c41a5808904360034839432f800e520a16ccfd9002a004c00889eb188107de0a0923300260054008802b1e0a17d41fb804112f6252403281f7132a349c05392fb113e0ea424385d70cfa1ae426241f7800e1e520a0c1410752001c0fb80a705b214dc00a8013002221a46e542d9814a101400a8013002225ec01887d902220dc443381b10e721cec2bc85f704c623d20fbc00703ee0aa600a80130022010438290b883f3219c4c887270f8a196a0fbc87d085a309400a801300221f5c3a088690222265433d886716d626420a0c1411102001c016836f0022004c00a8867132207dc02080651a9214dc3a98fef014e366c39b8da10bf20aa20fbc87f0283001c07c81119a3a029207cc0150026004433d86870d02488c4c885cd02b1001e008801500262d5407c9233002a004c0088869132a0f6c00a8011002603e49198141000e21a44ca8991022203e491981f7172e221c911867b0b9a281490041f787ee2374945883103ed044607c9233002a004c008832e800f3f640088013002a00ec6a38065222e001c1c183c106960d3410d80cb0546116c0a540078026005400881f9222e0e0c7ec81411322270c01680f9246600ec0328007190a21a44ca83b707724aac16c80771cd22d4c08885090eda049c2e093cc800f0044009801513860ea407c923307ee001c3468887065f35ac6a4801c800f03e41fb8011002600540a0899113860ea49198007110e19ec34382a99b86488a003c0f9246600b41b79117070600440098015028226444bd803b0062019443f8e4f05520214003898d0bf21cdc6a487e6855303e491980150026004401d80650fc61f7c0538f8f0a6d001e727836f06e209dc77d88ef000602bc494834f04ca086c39a800705510b6619782d9054507e688b83830022004c00a8141132207e41a2883107fd07e601680150026004401d806502063b044fd845303f20a8c284876d0ec2086c4d18bad13310ffe0088013002a05044c8834503ef0eec4268e6110f105064be80f980ca004c00a801100821ad403289c3002600540088041007626744d1850f08a207dc01e838303da0ffc7ec80cb028203e41a7834d0bca086c1e085290a4a0a8c3bf8b3b08ca21ca0fbc84d00563c144e183a9002a004c008911703ee34fc039819b08d2118470089fa8a1f26744d18d4700563c144e183a90026005400880410a1e445c69f9223176621644fd450f9a8e00ac78289c3075200540098011007639f41c1814b0c72032c79089fa88a326744d1806500563c144e183a9002a004c008897b007625240e68a65222e00f41c18fd907fe032c0a0834f1bb6086c91184870546175c8ad8bb508a211942698b3f19a6225a1ffc015002600444ce89a3007a3f640f68d4713860ea44bd89490062143c4cc927d07fe3ecc4fd877f2446031c9f5801c94cb00ac78283a90026005400880411a8e34fc91190d3176619ec8d089fa8a1f351c0158f0513860ea40098015002201043bc83ff222e07dc69f807324464bf47ec8bb31e4627ea1ffc7351a8e00ac78289c3075210c400a8013002225ec4a48031007a143c0f6927d1f660ccc4fd9223003a199c1ff499d80563c144e183a90026005400880410076351c6af9223133a445c5f7838313f6199c2ef85dd0196123424e814b20e607b453281590cf6344429b83330ee607e2532c84914ca3f645e6834b043630043984bcd87822284600887294cb21341219362933b00ac78289c30752357c91184f5005a00540098011023e26744fd864b0cce3c8c6ed85df0bba3f6442680cb093a29949b1499d823e00ac78289c30752357c9118015002600445aa88a102062f3443a8e0b16fe44348b146138026005400880411a8e189430986191e0a219c93a4997976a133465447538ece1d4a0fcc0150026004401d806505560a9c1bb838304363f646899116805b00b491981f90752004c008801510d24e5c4ca44b9893a326a016c1f9075212e431e89a30c82445c0098015002200b4911804100ca352c35acd27014d12e60fc83a9114a005400980110972265c35a8fd906fe217a35ac0150026004401d8d47068e1ad488b838928d64aba35ac02d2446216c3c0876b261e268a25cc4b9014e07e41d488a504b60dbc1fb88930cb31f5c5c641f9805a488c32c802b1e0a19f40fc89a30d9a089c00980150022010401d86b51cb6190ca2c46b583f2268c3c08fcd0cb200b43668487113622541fb801300220054113801d10ea3b041e08a4d014919660088013002a07e44d186b50cb2029a35ac7692751)) (q (ReplayFast.packedGroup 6 0x4bd444d88b30762171c631420d81f2005c19d83e1181a02e43228c4c81f34bd444d88b1069e0cec1f08c4101f208341b280f7077a1e5c160834519fe213c2e783ff87fe114e5b68b0087ff3b841d2c4a51d1639345fe420da5ea1f0c07c8cff188222bc44d88b311620d3c19d83e106fe45dc42a8857041a0da44b780f700e601c41de8839182634943c982c104de0fdc4278751068a173c23f90d120260b6453d8b071c9a2c7216ccee1054f221c43387d91629083619d83e105ce18241248e0d077a26c4154801b041a0704039842d0f56025c2a540f998824bd41f080f918021f4c07989f50132215c39485f281f30e94620833b07c20ffc07c8453054e01dc07982c118990a9e97a834f0ad2159c9f482a7009e0b6442a852c88a731045a987c501e6472a228c0f316a503e697a83e110ae03e21ffd2f5074a3104457889b116622c419d83e11c1a0ef40e083ff06ca27d488e85630ad2171c32e91731d5a10b2219ca7b165a2c746708ae887ff0cec1de81c122ee215442b89b1085a4a0404b8b3b075221242e485c50b8e1d448c8911d21ca17ca1d4c5e90bda15a452c43a58f8e31021a7c33b07c20e041b280ed06710d16048808f011a00b2154c33b07c20aa219ccb5318810b8e2d28dae85b30cec1f0836306ca389c30480f30553478470642a787c20dfc07cc7c513e9029e31084e70ed234e4052cedb1cb5019678e84850ea900564358a6a8027229ca398cbb005a107c6e640118d5605ca003c0072466004c00a8011008200c447c80a6800f00540098011183e004400a801300ca02945aa8fd9000e3f3407c8999045625ec4a4839503ed07e61a7834b031a0b5462141f786961c5438b834f031a0b54697411187b639a2032c06520e603e601880a70e0a001c00a8013002221a4433899513221f0c41a87d5048d01960088013002a351c01880a7080a001c7e6843112f6252403289a303f227ec15381110cf603e41d48d692446451c34b81f70fda00746778f2b0a6a3b4483242a7802600540088031014e1c1402087d7217107e601880a70e0a00440098015086221f408182a90fae07e2032c70f0062029c382801100ca004c00a802d000e10c443e804109ea0a9c4fd810305521f5c3ab878d0f72219c3d189910a861c9a154c431002a004c00888690222219c4ca867b14362642153c0071f9a10c401880a7002a004c008897b129212740fb87d70fda044400e8867172a03e467787af0f624d6c41d41f780620aa40534141a0621772018c0312466001c7e68b8d11022e4a018c015002600440188999000e3f340a08fd9045634841a587ad078221cc45080a504b60dbc21982808283427400a80130022001c6f38fcc806300ac78280071f9a00540098011006227ec0a0825b03ee0ea433385df01960a9c5aa83e10132029410d82810642350c29b42a780260054008803113f600ac782800703ee0ea433385dd091a1efc37f827d0e62152c03a824684fb1efc37f900c83ef05040acc89f25f505060158f05002a00440098c9c80633c9400a8011002616d44d1810300563c1444f83a91abe11a45ec400780260054008804100ca00c4839803b014e1cd4153827d0026005400881f713f605640a09233000e02940208d47244611a45f58bb30b562fbc1d489a30cf6445c0ee8f8d18960d144ca42a782b2001c052836f04c2098c1b88141246600540098011006241cc0158f0512f6252487f810b14aa175c1d48231913e3c9201dc7610dfa1d52018c70f002600540088159028248cc0158f05000e029413b897b129200c4118801d04fa0d1c01d887922961eb41d4895d054e0b6433e915b0bae0dbc8a490ff0216423c35c881e85b3004c00a801103ee27ec003802d0082351c032922317662fbc92242a785c60ce201dc0150026004413e8007014a00b41a38231003a1c3c0ac803b00ca0f048d48f6d069a10ec21e834b054e0a8c0658319044a0e3c0e680150026004401681f713f6056413b897b007625240188d47047205343c186350c460dbc1b881570e6a0ea4911810b103d09f60038013002200540fb89fb020600ec6a38fd905b20f041d2911706fa03c40a7814b0c6a09f21d2c007014a05640a09233087a07741d4832f913e418216ccfd9213a21e2118c141279e48ca0fbc141246600ac78281f70cce0ea444f823120c23f62118c007014a0504919802b1e0a07dc33383a90cde19b40ac8277002a004c008897b129200c41b783711fe6238c49082d9069e1784100823113b6127408589a30c26488a16cc141246600ac78281f70cde00540098011129225ec3368159000e02947f98b63122a0dc433383a9113e0364816915e83ef0054008801303ee26540a09233005621ac78241f7802a0cbc7cd8fd9000e02940fb80130022177c06585dd074a266424e89a307c24b7c88b8b9119f60b621d2cfd904860262197c007014a07dc0a092330bb205640098015002201044bd803b129200c46a38065068e349c19780a7003a177c5c285dd1912036c246911706de3fcc1318261203a488c88290730f7e1bfc39587310ef20a744d192af1a2218a41d4432f913a1fbc01587b91126314c66f83a5236507de009801500220504919802b1e0a32740fb8007014a056421d843d0356050491985df030e07340658013002a0044020897b0076) (ReplayFast.packedGroup 6 0x1d0659884cd091a13f2279cd310ac233cc82843298f0213cc57f863710c20ca42798aff0f0218dc42d88b301ea2c3460883891502041461f874127d240e425884a71fda2e5c1fb8c6a8e832c8c5868d3f163113ce3c083291566304459185d909e60e241c289ff15022b743158ce3161913ce2ec87810652304459184f302760ec451089ce89e717646fd878106522acc6088b2316323b8433384f315ba22cc431930286531e041bf80b715920ca40eb88650c6e1d0a194c32928fa2bfa194c8b1164622cc1bf8dfb161a17643a08ee106522884419474186fe02dc56487410bb21d0e09d8f0089e717642188741027637ec586878118221d0c43188af09e603ec2fd44f38c8601343c092af1c3e0064682809509e6396a3a1cb191646199c9824741944237ec7464515a8d21ec428a472790a6418238cc3431a6d1b8e2d68aa68d6b2c5432dc867166919161de83b7038210b22f1c2eb0bc63572175c2eb14f1178e2f18aaf21c62a9a2f1c49d0bc6344453e45e381b2178a309cb8921ad179661885e50c1f108c21080068bcb30c444a91e50bab1afc00345d3955e29a45548a9f1afa2a822dacb2315ba35f459a45ad90ce2aca29bc867166113de319921b0bda3edc242c0e9011911c62f485ed09623fb41eb83b888a30b044eb442f883e107401843dd8b9617240468849096a47da1d5c1b903410c46003826d23da200c188439b8e0e13a430886a906bb185c307861086630eac00342e785ce0922195c39b1c690a6642690f0851b1c143ff83dd1a4d0a26572868115dd06564358ab882d3200408bc803000d039e20c800680530ddc1f5802901ce1f145a987c703da03b4903836b25720cec19f808d022e22840d0816908ce47440e0842f02fe15248d1416986560a6414b83e7037e052a08bc47108d60cac14c82970dc60f9a073c84b0e0e1c242d688e0805330ec081802906ee22e4073876d0c9605a408b801700320cfc2e888e1109e1d0c998411787d60ddc08b819506c608d4046923b09ed0656426833d25cd045e1f58377023207140dc846705320d8c426811682d32284073876111720ddc3d682891dc205a410d8c5103290a2607388b911420fac1bb93f5046a0a34144828f8baa174c0464289851219742a487990f2228544f542899d5a1c14427929d067e001c04685491fed05a677087151d322c12073c0e702d1066e30d861509ce192a073c3eb06ee1c145a9828901ce066c1b1884f046a173c4f5419b96a60a240cd80e70e0a457445b88a107d60ddc3d6884d067a0cec4f5923b07ce1d3c3eb828f08ce0c4c198881b26b10cc640d8b34851f07246e442898e0a45745a983eb06ee0dac1b292b906760cfc4f5923b07ce1d540f18289051d05a645c88a107d60ddc3828b5322ba0cc41b292b906760cfc4f583e703c606840b484508663228445c83770662213419d835d27e61146770819487cf1c140038d9121ed0cc65a980e7032e1c1445c88a107d60ddc1b1884f046a46ec4f58ee1090a1d3c3c983bd032b3b9474641038ed6023e4598bf0811b0234047409186ee3b5c1f38c06811f0244047800680531144382819522ba06541bb87050f7e2d4c01487c511c20dac95c89f5109a0cfc08187190be2129c23d94770eaa20041448a5d03c60a3e0d081c108cd06561bb828f032a0bbc5a980290f8a0dac0d089f50532119c0e0842e851f1d841bb880304d61c143e288e1109a1d6483e85f0832b0a3c1bb800710022d4c01492cd11c2065495c8c13067e040c2a28ec2851f078c5a941658be617c42e2864880831ee43f68767008220fc19887050f4a14948b7898a808314dc3b387ed0e0a1ee43d287a30ff214943a7824504d2120c020800702ca179403a85ab13160a3c1a1884f245e16d427645e58ece1ee438287ed0f4a1e8c292874f04d21fe4122800702ca093c45b8add00ee37945f18ac882cb120c020870500e601c40b28fdd131646ec7a188c88b6b2c343dc87a300ee4a0c2b0855f1dc2341c29345ab8fda1c143dd88410abe1e8a29bc8b50fda1d9c38287510a6e0cc43b387ed0e0a1ee43d287a3107a21ec4c5855f23b514de3b387ed1c7911b61eb841908d914d665e8a828a4b1c14846433790d221ac586802b16010b0e3828e5482f305e416142d785ae0cda287c5c722e6374c427905126564a1c33144c59ba212ea230c6350bd9116e1128003136e0d2c0c68f1088a721a443583ff95ba00ac56843dd93161eaa01bc6bf0d7a00c201ac035006e0dca1d2c383181d0d3e3bc8c36868b2da445294730673001c3578c2a82e73ba48fd86ab02e63154106d3f90de903e64098442817f189c32b40bda5d2224c2c88894816f0f8419d92f5116222cc44d88af01f2005c00c83390e6a1f0c10680b70b9603ac05f8365189a45dc42a885700ea17bc1ee84bb02e2430404b842c816f1f0c10692f506721cd41a280f9113622cc458834f06760f8422980f7017a02dc41c884f07fe10b404a8e5d24c618543158cf486730d1407c92f511360cec1d285d1109e0ce437e8b3110ce2c4a19cc0f908a6039c19c445381f2005c19d83e1189a10a603a9056817f083407c85d1068a4bd444d88b311620cec1f08d290c4203d42148609085a0ef404b80bf23590e961a292f51136114c97a88b111360d14770834f07490d1607c8019002e)))) (q (q (q (ReplayFast.packedGroup 6 0x37b245ecb1916262a3c3a1c50b1725182e1858272894b12942f1c75d174112962528e0f053b12942f18acb15a20a7456c45e3894a178c3338b1515c62a3c285832108760f047a488788bc7330c5ca886715c512962448aff04db03242ee420d802218bc136820d262a44bc4588b1e841b09b40b98735002218bc113820d163d09b6008862f0b9a09b489788b1094909b640781730e6a004431785cd094a083645881eb90b63c943c34173802218bc0b9912f132a22c458e41738b9a07ac136822702e6083435a44bf90ce2c52106c1731162083454d886925f62a12106c4bf02e602fc2e285e3159a2b2c6458f4c82e722c405f8227041a05cc3c345e391620c8460a843b25f6103a25fc8b10b9a2a9c556820d0b5909b62e684a484cf101421d41eb885600460f58267002217141368aff0b9a1b8c58c8f23150109b62e6826d10ce0d5645989d285d71f849ba426d844e07ac2e285cd04da2a7c5578a69154e2aa45518aa10cce35f2136c22703d600442e285cd04da0d542f1809b05d6383c25f849d193629d22f1ca81091216d225fc6670d02178a14ec68121c509b60f58267802228a20f5c22704ce189c45e885f070a2fe42e88c550f0e0a740f586a90e8507ae0f587f9109a2124003826d04324c6430586f508ae446a14ec24d133636aa0f5c1eb0d5a1bd2133c0bf097e1aa435680070c4e1fe4426884916e2099c458885f053a47b410c4bcd8b9a17443fc899d246243cc8bf8e10897f2f3431385d10b9e22c425f8619270e04625e6c0bf002217142e6875d0ed62f34a034b718c4e0e2c5ee4743812a1d0a3e5c5850de107d60fa860183761bd20fac6f50f9607d225fc4ef0b021bc2008c5cf00261f04300889b16e2189c00886ab226a35c497484be96e31fe4300889b16e232ec9514b718b8a004c2e6860111360fdc43887ad013637745b8845310d629d45878f8d154d2dc65608b8f156d27b65668c8914d9180630086bd16e118065b880130ff2213442486010d7e001c44d889310b6217c766829d071526763fc91ed10b120364028807000d1f0644d8e028e8713ac08c861889131d0c57f43559aba2b7a04dc29b044e1bfc3df820b0eba0d5409d809b1e4a226c459885311621b2422587f90b9e174424492f1001a284445787a50a9620340398093061e05ec87982f289131fe43df827d137612246e88e688d931efc37f891b04fa421c3d1444b8c22185c0e38eb10d8e16243d1409b86aa082c11380b720c2226c42a88530f82026c3fc8bd90c22185c19f913e86ab082c3df82270b8a3c945ec889b22e61d7437f84af17ce0304739821502321ea43d280930895082e3df829b1d7626745d086210b8a21845ec8355041627b4364903913192e8637f87bf0e563aeca1592f1016e402a14dc7770536267638087bf1d761cac256847d13392686381925c85371ddc4d080f52856266407a822702761ddc7ce80bf1bf618ac37f87bf1d761cac14d943b09663f7405249a18dfe26824d3c9a711360ca24d0c7770e32268404641c582ce39741dc81c50c31266607a86fd17421c644cc808d24be303e1348bba93332e8405b80f50eee1bf400d85cf09d23a7c5c486fd13321efc2568c6d272615aa5d0c6fd0eee03d46078f1b17421fe45c4942a981f03d43bb84e72855301e55e8ab914d63c8c54e4bfd867e48ec5b54bf1a22a363c0e480bd090d2f8619b8aba97b721ac5894bcd90ce2c445718a8f154e322c5794bbd9126072444842eb85d62bda5c4c62b0ed2139c80c859106b90aa6190880f249d02e619d83e101320ef405c819705512db651b89fd01091f2e0398e2e8c7f1dc43e543fd83e618fc37d43c587f60ff41e2921e96d7353c3a74b5587e639a24d1c33d13452ce61be93be82e7226c3138172951b2a94775868700562aca532c8b12889297644d8f88943737cc3fc40a5814a396c3088619012a44ca50acabf156a29ac502cd7d156d27ee1bd91f893df1c0c12349eb867a0cfc04649d787ee2fb2358d14b07e630044ef45e58d5e1ac2106d1fb0c4e1aac00885e50419273e2c8848693470cec19f909108fa02324cec6ff04b250ea4ccc75d04b250aa4cac76b1f391ac6358800686870d0c046499180361c2478e49238e1e367c4c886ff068e1cac25b898d2072248c734499193221bfc3df872b0e5a12dc2578241046e03a603b808d01d217b24c8cac90b8e3c024c6c6ff0e561cb4a1d8a1112fb3f442c587a492f70d1c595897b0fe6171c4f78d9f05821bfc39588af1fa226ea4bdcb2b0dfe25ec7b38bd9068602342578d9f0e5525ee4d089ee8fe71bfc7b38bd91e620d0c257808c8fe31fc43f9800692df3f4c7fb49498ff2459a490c0d90f62178406c89b70e222ce41a88191220923e63ed93d110312386463849516c523763bf817891930cec1de48af909221ce3d2858b0f5121964008e7890b321242e785cd0ac71e943d585630a9520c62c387aa8ff317442e7808c8fab18ec1c080f1029d1f3e1c38bde8f77058c56e41498cce2c6455987bb0b9a203c3b5837f17b60ca457780510b4a1f3c32f92f3098613a40a48aef0bb2032427e47cf8d661adc30287cf1fce001a3ddcb0d0d9a3a343cac8331dc11d06591832915de2cc43a0875382762a323a1c66716311d06586832915de2cc459a8b230b4a18ec3a093e91489) (ReplayFast.packedGroup 6 0x1c5443a8a9d069a2304116843107a240c45d544dd90a212345f384dd10f221c40938bc5153a0f04460834b16fe117410d84b1096e014415692e496db1b3477285c7158a21f44288b6d0be228942f6848d156e188c2d28abb0d0e312c28285fb039a010c07d814b178a2f9e3d687bf25612f1643c887108b223025b6c5c701de4cac5a9854316cb4a346144ab1957e4704202888708622ac454e8ee5158a41dc8cc870517362b0478f94690fbe10144de8a3713fa2d94493892b16da36a408381a7238a23825cdc8351c1239a25b2c7d9080a44946d4908f1a420992558cabf1dca21f44de8a3713fa15dc4e18ac5156a103c83b8d1d0e0a1f5c3ef8da30f5a1efc5a98ac103021c543898f1f224a3dbc246908f276e2ae4882849f020e3b123cec79d159112f62be82f511d5111e55b8ac1093a4d6c3898ac10f5e1ec455b8a37137a20ec2d28abd0d9a2d8c46a8ac1093a17644078505175a1c4c3d683a7097a111c54e822b1936011a223d3c127fe01cc2a18446952f27ac1b446e58f6208a47bb44818c5630640278f751a2e1da42738529014a120437285c51b752a46767823d01d5288635681151ad128062f2889491c31c54389822511c126861908c9f17ae1ff44758b5b1b590ff645683fc932b071c916497b8b7a16043548d5892734f4ca2b451580c214523a0c2270e811e6e015879a8dd317d437443e780360f9a41bc02b156113de07584f68e33173c38c428d8ffe0a322e5c01b13410e6e0158a00807f173401f4303860620da161c7ed05850aee2e7839a82ff00ac15d417b8ffe3432075c5c902f50236075808c82d705ac046417182e20232070c0e101190396072808c82ef05dc04640c5818a023205dc0bb01190306060808c82f7172c04640ad815a023200cc01902fd005e00b817a9247005c0bf4119802e0462453c7bf115d1fce30c86170d7e1af44ce47e78cce4d2a336c66d093217721f4c37707d11f5633685510bb91f0634987f68e932c6458a8b130e922c3a208c97b0821002e0058a7c8e93407c57147199dba184237ac8a728e6224444a8805083e00b2376cb8315c51ba664385fb1706041453746af88a62ad219cc8a50cb6108c21083388cb7229444a88930c1b201c2f2408ba2ba022a279c86925d910464918ab286870d041a143b190f21ccc16ec3c10d85022e0458006837317d4366867d03724a9a146c70505ba0a3219fc4111c9e221a0f5c95309b106260c481910db100765758b2d0d9a17d46af8b1500564a9c5c1400b803a0ec457581eb0c8218bc005813b165a2c7c5848d5f162907ae005801d02762c5432d800b0762226c89781ea803b18ec19f801d162a171c9bf93c50c76007458a85c726fe00ac19f83b1001640e45a980e51d2613ca00ec01d0c76219c3fa8b34803b18ec4338b35003a226c897401d90ce2cd419f83b100162a5c3c38723003a2c7c596825b15d60dcc07d8be71abe2c2200ec8a5067e12bc25b863b10be193419f83b10c1a04fc0f785ed00ee172c00e82b7115e3f44996460d8dea1bec35785bc867f412c19f863b0762002c54b8b2d04b60e641b7915311363ba49d243678782475219fc63b225e18ec9f4860c837300ac58a411d81e20e0431d8053152234b43ea81b90dd2317c08e8f93067e12dc86a942706cd1ba63ea83810c7634b40dc8b9b24a204721d8c3b10dd22c54015800b027624e459a8869158a2d4c74346e987620e1c3218da70cb512fe64882188763002c25f800b076204ec306cb151136196a004c00916c90ec600583b1097f218c97d83988763190c44d8b3510ce2c549f486b509624ff2005c3b10016176430684bf164d002e557838128b6002c31d8a090186014c7c9407f80fe02043f3460d868e183459a8a090dd21d744338b150b8e1fca374c60d269112fe3068afb14122a5c59a8d0f078212fc35ac63b207203bc8ea43b18c1a2cd49ac83b10d691836015860d1c9241aa306c00b11362dc42e8c7050ffe4454a338d8f17e22ef42108331090e16245d143158c76217a005c7c1001505ce3b48f871712044e08992168017002c3178b3502e6265442f88b126b21bb43828719262e48ec3088617038e0cc404b93191b2a1b1a005c705071205cc3178315166a4d6400584be862b215459a9359109e4c5c27490b282e718bc2e68b15062a0e040b98bc50cb505ce59385d102e6226c7ba45d18b9a1ad218ac7f90ba22134424862f1442030c59386e9022a18349168759040e083c0b9831506ce067c5bc417395d6171457d849d0b9a2c5439a8dd902e51ba651085c50c5e2654029885f10c2173458a85d1255e053c0a880ed0e921ba430c84eb0e8a2674a0988990cb51ba62e688490dd206f486c929d21421b1a3a4c5d10e920c5430c845f0dd243621f4c3e908cd2e760e48b9c982b076c36e4c13953e10145594a098c7628222e1c5cd0c5e04542e14b89971230b25fec84b17f30cf45fe4bd98c2a43640a64bc794d62afc2e0ce4d1575111e2e08ebf012a111a5d0c4e91d3d0d860cf82e506c20fd2005ccff001621d431d91db1d123e8a5b8c38903ad05b644a8c2f02da28a62118006917b226c750465986420a7612d829c894b328c9ee429d84560a02008c5c50b9a226c5e385cd041a0044215889b0ff2171440784a5053a1b3445e886715362cc497582c10cb2)) (q (ReplayFast.packedGroup 6 0x81c1234999888e2ae455f8a6b1332269607a85c0933316944de8a37150a36b43e7c045064207740978c61195646fc1a483d28a2f13d455f87df1b4a03d48b28aba888f004c2ec87cf0cce2af41138ac5005e145c223498d8d1a449a447c5a51f4a4e7c41187e111d62d6a28bc75d285500be8258ab500261b34113802b15922b140178ac10a2e516c65192e5150a1fd619082670782473228bc02b1592004c3828d0b05c71da42e68b88805f004c825822700562b245628e69078200bc4cc8ca3178d00be55a802b1592145c54240138026223c55c813b157a00bc3338de3157d01a655d867d25d900be447813b157a00bc1298abf156a3b945648013134a1dd403487f4805f004c4d28f7105c6223c09d8abf005e0dec603402f911e004c4d2877502762af4017831485c7269445d880f00260b8c4c69437153926364d280130eea223c09d83470f7e26324d2c8bb20962ad44d28253157e2adc4478ab902762af43338013101e169460385dd05c6123454289ef86421efc37f8e83104126961298abf156e223c09d8abd1586269456489ef1abe2aec44d8d1e942b177c06583812066073436f49ef844e2b148258253157e223c55c813b157a199c50a49a5911e04ec77148bb844e2b1245cc76f117516fe25a8b3b0b7e30dc399807513dd223e561888f150a089c56288b901562b2245cc89b1e4a004a447c88f01ea2aea447c88f071229ac1c28ab50026089c56287cf1c9a0774564802b157a19f436e85a5156e226c5e0488f844e004c3bb8bf715761f3c447889b15920b8ca27488f9bfa004a2b5d04b1569080e380808c8027089c2b5889b0406004c07a801304064acc55b82e315862aec97f8d4c8407080c3e7c253157d080e1138a850ad6004c5618ac504062adc3c3889b10b63d1431d8abb1d6e29aa101c7cf002618dc4478a6b117231a410148b9913615aa447c56b11361f3c009863710be047c830838a8f9f0bbc2b5c22715922b0c56287d9062a2af40098dc711622afc56193c70ad6137607a8d0a862b219c56440138276004c26e40698c8618ac5358abb03ba31ca009c315111e01a400986f5157619ec5c88a6b0c861f3a034ca9d0276094c55f8227156a01a4603488f957204ec55e831504a62afc3338227158a226c8258e2b18362ad45428a6b03ba0c842208e590db10c5609d8abd15722b0455b889b062a29ac447866710e22afc8b691011539223e5ca8ab8862b089c5628ab715722b0456186a5157e508418a8aba8d4b22949ee43159572089c5608ab7093a0b8c3c390211b262a72171c253157e15ac55e8389158a1a9444d8ca322620c5455b8abb05c62ae2375cab71abe2aea352cac91dca15ae09d839d20960b8631d940107121ad49f4903924e22d4c1b083f5024e0b8475d82ad009a41421ced193027501a656286cd158601a41ce84dd9dca2b221cec89b14ba2b04431865915090cb63bf832c84a70e74564825313bd0e764e182531dca283456384dd116a087443c86a5153a0e749778ac0873b3b9412989c3141a2b1c26e88b5043a21e43528a9d2782150c55c839d0bba123424e856b0b662ada352c3471ba222e226ec87104a7270c55a8b5303021efc56087b90f5a1b343528ac7111e227c12983f7134a2ae426e86ea934b1a9456387bf15821ee436687ad16a60604447889f0e2a418454e8713146e27f41ce8cb2911f2b1455a87130e2a28dc4fe8ac9081e08745588f1f1ede2ae40d88445093e3b12129c7ad0f7e2b043528ac70f722b1455a87130e2a2d4c0c08a3713fa418454e822d04a62b2488a8e5715862aec47c90ff1d8a154440c87d71349094e4de8a3713fa1b34433821d04a62ae2352cab516a606043df87b9158a1f143d688b110ea41841e0819f033a2a74352865b1592103c7728a4d19aa2a1455c813b22022dc453546a5956a0fdc21392e9134a1a944478f911575269655a89df0f5a1efc5a981811122224c35583f70dd72aec352cac110ea0f048308a9d137a28dc4fe86cd0e2a08b487f8b9706e210f408581e111c2245226ecc5d10ea21c40cf8b52873b23c44de8a370d9a0e749ad87170e261eb4169883b10ce277c564439d891a12742ed84dd073a2a7226ecab7137a28dc36690610aee270c44f8ac5156a2b24772886709ba06045a993ba89bb20ec33b87b1063e25cc411881b12d626921cec39d069a219c1e0914b15910e762ac89bd146e1b3455e84dd158225bc1ce883b045a38b438b439d80561374560896f159215644de8a3713fa177c5c285dd0112125c4ed83c1073a1c5446287ad03fe21ec14786a520fe1baa4b7c8f11dd9156606d8558917321a43758ab8906b1f646ba46eb9dca21a49e08a9d11722ad426e8ac1116a2b147ae94690d9a26f451b89fd10ce094c3d79235107633a404446a590d222e455a86cd0cf62ac226ec6ff173508764348ee50b8e137455f89c312de21e443886a50dd61bfc41a84b7043a0d8437085ec8dd721e41e08871074e171c37585c7213e17b4370907e8dd7032c995834d0a864f0454e46a58b8e436c9f4923f0c6a1bac352865e92df171c3d687bf0f8e2d4c560896f0e26123486d93e9216a067c370887489bb3b942e38869137a28dc43e88510d9a2db426e90db27d2032c99585431a761a945f2867b16ca1eb43df8b5317ce2b040c0819f276e) (ReplayFast.packedGroup 6 0x2aa472682e2824f0e2c534812702762a9c187813f1542345455289f1083904fe1878aad14d2352c55283871552189c0fa88b915663ebc09f438794d22a7c0938aa3061e04ec553838b0cce35f4557876f10ba228c2d6430f824e04ec5538aa3155a0e2c5348a9f061e2a846a58aa5070e189c55486671afa089c5574387a8362182187caad07162a0c1878aa50c560e1a187c12702762a9c534841d061e16b220ecd3f1551049e5418aad0716049c31b838790c2217c3bd8aaf01560b8e44d8ab2824f2a0c54f838b05c62ab45348aa11a962a943108bb710c2217c3c3882f1146049c37142e3955a096c5348a19154201146a58aa517ee1dbc67e8aae841b21f46098b93155a29a44338869154e2a743828371110e2e5c07d867b154a173430d920109d2379415c83e3068626c209fc13f02ff1c144338869154e004c171817f0136143a09fd04f155902fe45885c5017e189c09f8dbb0c2e1ab48658dd2827f189c42f8f45017e04fc23d907d21ca01cc9398565215a115c43d413f8c4e2eda05fc0bf0c4e22c463440bf8c4e02fc458885f027e08349cb834590d2004a106c8b122620ce45958aef15662a6c1158aff1eee1eb4506413f9162189c62e813f0df6111c8b941378e0a4c5a05fc0bf11621d7431386cd041a04dc30a861724ee1aa462384ef00360d1437d81ef18021cc45bd82e510f50d162de856700ea2dea09bc62710be04dc9ca83390c4e004c8338f0086730c3c45281f50baa217c1c383390cb61efc37f80bd258a10720fac345061e1754a178775114a22e419c865b0f7e1bfc97492c50bca07d219bc7dd1c350c3e19b85d5114a0c3c40588090b8610762f28601000d0c3e19b85d5114a50bc2268895061e10743fd882b0df2001a20ec8a50baa217ca17841d066e1a943c383850f9607d2226c60d066d107619b860d0dea1ba42ea88a50056256478485c10c860ce4009839910d6114c5898a8f0cb22a9a19bc643083a22942ea885f285e519c19b83850f0e113432d4337883a22942ea942f28ce1e74290877d094a225c33d86ab00260cdc015886b172229d244bc89725d207d2290c41d0baa50bca33941a883b22942ea885f0b8252345de923d000e10741c583f7285e21d44ef8b5303de067c37d85211b811e76449889108421792226c41d083e001c2f285d50b6211346d346e980562c44435833904a5190e45290608bab519c19c80130c4e175419b464190d629d22eac339002600ac5ed802b0c8218f419c8013114a1ba433d886b1122517c57145c3914a170a2e8ca7501b22bca2e1d1e5140105b60b694530bc9170631e8781285d156e51488948aa71cf417c873889bb1af42ea43a5915237842f28890870306c41938c950d350dee35486ad000d099e12a86168227095430b8611022a044c195425590922cf43fc42478fb6204482c8c5a83e7237c5ad822d0e35075e030855b0aa623847aa825482e71f8c5e740a783e622fc1d24037885e00dc44a408f8bbe17745c29106805f130c2eb4013802600bc3b48ab7014e2ae43ae8ac1048e2e52017c173011e029c55c802f14d6091c6448a9c82e700bc53580a7157205cc55d84dd157e22c48809061153905ce0b9802f044e004c05f81d70c56139c052804f05261c145dd41d7805e02fc55f8ab5044e2b145358247140905ce0178a6b156a089c562824710c22174458889b157e2b245e3862b140900be01780130c5e216c44d8ac903ae05cc2e68ee483af004c317885b11362b241bd8227158a029c382820b10ce2af42e18e6d1c6a130c799402f814e2ae4123802f0c862adc0eb8b95158100be1bd885b04ce226c5648abf10ce00bc55e426790b6089c133437b8c82195a0ebd42b014f089c00983810eba029c5a38abe814f2b140eb85c1009e004c1c0904b156a29ac05382470d9a0dec50245c18b82004a1c0c013070217063b581d714d603d455d8b4709ba2afa1c0c0a7150a4b940eb8a6b20962ad40098227158a318455b87690c6e145c32b889b0b822b221bdc75d0c6e12d4294852d09ca16fa133cab7158a2aec12388b111362afc56485a513c5075e82580131412075c564889b1c0617420ebcab5002628245428227158a0c841c08266814f004c0538a0928b60472053c25303ae0dec55a9177117629ac55f82470026203c26e8abb014e281226ece4d1a7e1e720ebca6b002632d4562897b157e137442f81d70c422a1455d8ec113fa266226ec01312f62afc53589a5150a45e43108abb09ba27f60158d3f157926964bd8a6b1136004c65a8ac51166266655f8ab5081e2fb24bdc63317b915ae755808c888f15944bd424784a622ec55f856b159226641238669157a111c55c8dc7134a21bc35a8a6b0f7e004c38284dd1c9a2a1455d85c10a1d26962238ab90ad6412c55a88790782103c26e8a4d150913765648abf0026282426e4999831606448258ab5081e10f22b5c013088e2ae444d887110ea48141778bf08a2f18dc78442478ad62afc2238ab9048e2adc28b8a6b0b82269454245c1957e29ac407801304ee013c05385c08a2f10c443e840f0026111c55c8a09150a0c8421d838187821ad47724247957e111c55c80130b4a145c4cc8a090c76263400984f51b4a1c142d28a851b5a1eb43f087d7137a28dc4fe888f16862b045b1875d018635b439682c50702))) (q (q (ReplayFast.packedGroup 6 0x4740fa829d8dfe3aec3df8a110e5608664be87a883eb04746f181f4823b004405b83448023004408e87750dfe0864396829d016e1f3429a429d9536089c59a8011023a1dd479288b315ba0c8437f82190e5612cc5598259066108663df811d84321594598811d044e2cd49758e4915ba2a6c1908b2b053a2aca10cc22704310e7e1a1884e843300443b4811d0aca1c1410c884f20ba004c7b3834309c22daa10cc42b01d6213400887051536159408e904b166a0e7c3b4905d00260b040d6886f23b6266c4dd87a50962086469d874d21cd10ae3828b35023a2acc54d904b15ba00443b48b2b045610ac2738755049e44aa215caff2096159459a811d15662cac5918b0d25d633fc58c8ee109122b7454d8321045627a451386d91b5e10ac1e684350ffa095c895442b94c6289c04485de873f2b745598b230a2e3da4540839f19fe004c1e18f2c873f2c8c244930682a713841a1411d8022054c1cf89fb02390e7ea2d8227090104760a985650022516c08e8b2310662c320a9d04b016e483a08ecb0d1dc23a2a022c13b091100468258add008a2acc08e8a810aca2c8c5778011161a089c59a879519c101160a987bf023a2a042b28b2315de00445868a9b008a2cd42d28eb7073e3d62022ca9b15de0474540804500222c342159377263d112e1878b30873f0e7c598415395de2a6c08e8a81165608ac0a9442b898613346f58b3082a7089c8258b3518c22b7208ec2270aca054c08e8ab3153618ec0088aef161a2cd4825842b1662096c2258b2b0dfe1efc2cb90bf1425165e54d8add0642086c140444b9e8240a45c1442ba0962cd42b28153023a2a6c31d8aef16461c14208870f20ba004c1c38343109e03ac160842b28f23c64870442b8fae1eea1c3c5c90bda17a4077826d96a62d720a9caff0022047c2b28b2315de2c3454d8a6313d2412c56e8227166a16940a985e3165603246d78b1919fe004c97583470bba19c433986e5026a238c47d80dd041702bc66341538ea62cc204dc48d00190046029809b04da2bfc62f8ab30b8a18bc2b28a9b044e10ac59a8153241e4bec7a08b2b1b3e082c63d801082a72a6c2158add044e2cd41908c5f156615940a983318026103c9fb41538e0a10ac2e2862f25f64c5c7b384e923fa2fbc5b581c710aa52141988153135a03bc5a9426d8bb21594591826d070e1222136c09b0aca17645918aef044e2cd42d2862f04da3c94105875d02762854008c20b0eba1bfc3df82270d920044225426d8bb209b21c3ccff02760e1c975409b8b2e159454d822715022c8c5778b350b4a026c0648f588b2f1714310859723fa319c30b459795362a04577804509862bbc9bb91728acb15946f18b2a88232acc595875d0821159654d88b1272e270c830801315ba3b9c559455b8e1e2bbc15f94790fae200c62c8b308a6b3c0400945298eea3042290c3391e024e5c129450f8fae32043a741ad876e26c4322830b0ea1050e3ba84b517ee050c0d6439f891a0e7a277c0970126121c94744c19b622e74a46445795c229cc6708ace889b01140ee85a5025e3d640658cc0888f3b8436e441d8b1a36c21ffc08d06c90e7e3ae8f16871716d457743878e0a36344f58bf90a9213a42608978861f1fb43d242e385c620e432f86630b12001a171c17517150b2e42685e8854b206441182cb05ea2d82106c67d0d0e0ffa0bec4b50eea18dc29685290b0216fa0b6ca9102da300407983f30be21ca42578a9682db05f40b6839f04071c0c101417d952217c40b6c4b7278104fe33f86690b2e1b5a093c851071e0e54093802b1926103c82e824b04364fdc1278313248a1cbc28482a4824f0f0c1a68cc7192e0484320408780ea1f4c04340c39506049c556813f02da2a9c54180c3024e2ab40278a69153e2e343eb82e315460c3c5548a0f1a7e2a74552831b113a08340be861f0f0a0294261853486372244449842109b90c3e5568a9f113e4bec88442e38fae2a0c5568a9f141e2a740ac8a9f15062aa43338cfb0cf62d1444c89d7155d05f63df8f250dfe22743d28a11001a3aec25a878a82db049c5568a83005604fe6098b92824f049c5348a9f027e2a946648a9d0b5a05f4554889f02d905fe2f2855a82fb34fc552413f824e29a454f8a83146626e44fc813f155e0c840be817f155207745f6840308020fe4655820d05c60c3c0c6866b0a7219ec69c85df15450c3e1e99023237236b2171c4e7146a0aa61278d26841b29a454f8aa903ba2abc51989b915420aa42e991b90cd61f3a0bfc89f1c0505f62d68126827f049c2d6889d1c05049e553812714d200ac5598cf1153d049e5528a83153e2a9c0158ab3041a1f5c6098a69024e1c146c6813f15423ea43128aaf17da2aa209fc7d7146626e44fc8045224a393c876831b049e1d6426184e90a0614041a185730aa22a745a18cb102f9049e5538a8300562acc1068aa7154a17343eb8a9f00562acc3829125049e1d6427493172785030e1c5812701862a9409f817f156507d682e8cff002504fe534813f00560ce47898aa7155252443108aa30cce174a061ca9f14d204fc55081f51546030c01583391e262a9c5548aaf0cfa3382061ca69027e2acc7268aa910ce18cc55380c3215d07d62ec81f51566219c5538cff068907d60158339083a2a9a09fc76910c22174315863d154a) (ReplayFast.packedGroup 6 0x130c3ac87d7103904ae0a4885104ee028404e811b050a3e0c127821b03b20a943c6812b06d20f0414c412b867627ac51b84e11a4e04aa152c705013a028c3f687651fca1d6214ccf9907d628ea136c4a70bdd090638284e90eb218444ca861683b3032c7c1809d029209dc08d805700b201e403d807d00aa285c04f812f145603c452191c70142028c5c78a3f0eca208c52d40f9813e0f041f580f9147505263af8a3f0eb6296c38280a1013a028c7c18505043612346f78730819f27ac04840458e0a209a01fc9170db100b6016803f0e161c340bb884b0f42150c1eb83bc805b00b42de803f0a86151c1eb80cf000d00b61a183410a9220da008cc1d00ed002e0088329005a378c005402d805a2bfc00880c9008a0dfc1c48ab319362a02022c011008a1dac00580e991622172022c02d02761484005402d801614840168b2b0f7e004400581d9046e090427b402d80164b742e386330e1e41443cf92711fee4e34016855b161900fe4dd883680170044591800b044e2cd401f804514123dac8bc8411150203d41c2870f15ba07741948aef0b4a42bc2234045807e002c008804516561ddc3df86ff0e5a1cac11b8241095e12dc07580e8808b0114598803f044e002c008870f06522bbc52285c727d2414432e866324e23abc0b78ba304da05da022c03f01ea004201fc00b1646004457f8045091200fc7428b2b06522e54577403f807e2a02022c13b0ed60e6a01fcb23002205243b58045007d0526005801113fe218201fc227001600443c0838b070a2f7a005c2271646002c31d8a8120962b740ee863715de188459a85a5007e215ca3d8446807f00fc00883c9001618dc31d8a8120961dac02885d913523bcc16f403f801618ec14c400b80220ca4825800b054a18bc586834715de2bfc5918011044e1d0459a876b0b4a1c146d78b1919fe00fc564884f1f963c74127824a80172acc5778b230292047c3178b0d061e2c642449123044e002a187c011027633fc3b5803f0e0a457442789eb0a923fdc1f3414995662bbc57f8b2300222a04187813b23e62cd40a4838a861f2c8c24482270b690a965408b2315ba077464b8ac9044e33fc244838a85332cc454085d90c6e26a46a58aee845315241a14219a716186a0ecc6ff217d073e35588ad0bd622b465d8b69000d06d6157821882bb1c14187412b90d2298a08cc4a31e5e1362084cb850bba402488240cf82ea2d2202fc59d0cfe1b5a004cb35024e2c8c38a8713019e060408485a50b3a002402f81191565017e5318a2719660d1c577848d16462bfc09590410c9a017c5918a63144e2c3477085d721921b6424084a1039e2e7c79c412b96324fa471486390cf6287c5404009966a1694577818100be12344f48a270d9e19ac3398b1915fe436c9f48119208218e455991c9161a360c11290c9015a0022084c18100ba2cd4389848d0e2a10c45318a271046206417a8109031619ac33986dd16322bfc33d93e902322acc7ea822b0c460c8c58689350d1212f208cc3eb23a9042640c882305ea017438a821b0862298c51386df0dae07640e784451502021449e83231a422acc1f583791a060daa067cb350e2a1c4c09384311646298c4f48a27019e01842ab84950aa23d5c81886df104611140d582f5149223bc042893d0646087c13c88cb01fa0dca067cb350e26123438a812708622c8c53189e9144e033c115822d15360a9446f88e316c616542d2859d12a6235c577804b02322bfc24b8c0b13b6177c33386cf0daa0424586812b16621db42738527009a1702095cb9f11d623cc0ae927b020e06d2084c5f90bf6042496a84d88233169457789e914c6238c4a7848d0bb2128423a812b01960464540863927d22c642f485d708d104ae86d8b190bae2c34234861f0bdd04662d28aef13d2289c095812f01f6074c369902321922e7c5868bc91661033e59a871504361c4c0938b2315660fac067822908e6124423a89eb24122bbc29d8363011a2a041bb8eb30232329c58641199a722f240e381188453176453189e9144e0a641bb837915362a0411489bf11c603f44a78373094209e466b429984360fac2ec843114c627a4513836b019603c414c8a8111c6253c25085a5054a26fc07e921485330fac10d822915360ddc1b580f323a9033e559812707d62cd438a821b0e261c3c06480cf04522a6c1bb803d18a20dac1b18299159227ac78085492655033e3898aff092e2e3c38780c915661c5453189e911c6235c1f58aff019e10c45918a6313d2177c2df8a9b054a012c01e86d50b8304bc54045bf87d62bfc06788790e1e298c5138277137e16fc540912d16a516fe07e8cca819f086c5318a2701960dac1bb83791536033c54045bd882e4d7c2a193ec8b2f39740e545659fee121c32e45179ac21caa240c4d91e5e1282215c6830fcd049e980834515922b744608b3715660f0c2158aff069a032c2408f01144a049a240c34515922b745598b23166a23042158aff19263c945958225045a0f0c1a68a6313d2289c57784810b8e11a48148b191ffe3f248238f3516ad12064608345156610ac57f8ac915ba3c9459583c3069a032c2f8848d1de110ae5648add07860d34069842b1e4a2caa215cadd15923d7c6498a63144e276c778434591824bea198c0e50bdd07d614781770cc65024171411d8eea)) (q (ReplayFast.packedGroup 6 0x150403b406b962a089c58b4059951216044224057940625743d2404b8ed61ffc382874f083a1302010c05500420c5c025403380aa008401988ec80ab02840358a5f01f228bc02c80571496412ca3d805514560e7435a863b05c2476c4379039070e4f84072405580aa1044523405780aa291c04f80a300ae0274527405780d6015c52f405980d6297c050813b149601545218a47014601646d78a4e80b301ac52f80a10276292c02bc339039d0156050806b14be03e4517809f014e28ec02a837f071228cc51580f50276292c64b82df146e4e5c527405580d6297c07c8a2f01ea015452780a100d6297c07c8a2f148604ec5258057147e3d2c14d8a5280af01ac52f80f91bf628ba02ac05500d622c452f405580d6297c03c807b00ae01f402a8059014203e45178e151bfa2fd451f8a17148604ec5258f4b1c8e293a053c06b2096297a050c06b14be028407c8a2f0ed603a40a480a714850526527814901f228bc0358a5f141203d45158e4d148d029e07c8a2f00d6297c050876b01d2293c04f80a3014e03e4517806b14be01f403d807900b2015402b829b1bf60ca450b40a1829203e4517806b14be028404f8385030628ea0a4c0f9145e01ac52f876b013e028c5318cdb0672293c44d8b7119ce28ac51982df1e8a029e523809d87921b72035c06b049e027451b8a61091102760538a3b013a39fc52d40a780ae016403c807b00fa0154035824f014e290439d87d7184e027452d8be31f32271c51b83c107ee1ee462440a7813a296c3f68149147607640538a62829301ac1278149146e29841b78a6307ee22ac5fd414981f228bc3b383330b563d443f6870500d609a4135942307ae01dc0a48a4f07ce291c5d09227068605ac20c81e31d2a165a0a4c8bf03e221142368148813b0284051907510461f5c3d6809d14ae029c53181d91476298c11d888513864a4a11dcc6f00d5029e03580f9145e09ac1278d2b00d6224c44c889f24920a14527409da0ea1f5c407806b049e1cd46198a63184e1e9438693251126228444f84bc80d70e9452789c3054a291c1d28a4f147608ec515806b013a027c09681d901f62fac531406b80d628fc51d823b1456029c07c8a2f013a027c0518a430736294c01d812f0986036427f8d57146508ee05382a5074a293c0358a3f01f228bc04e80a30476290c1cd8a531fc600ea11dca470c5211a44e3840507f2298c51b86ab251e495a0a4c5b1000d029e03c807b00ae01f402a805914820e94527814914b608ec19a8a6302fe28dc21783f707f2029c51d442f874a293c0a48a5b066a298c4e38a3b014e360421743358292296c1d28a4f10d2474c12943319ca6221a053c06b1f82123404e82a5148e0e9452780f9145e027c05383331456014409782ab01960ddc51980d9148618742f9423b80f201ec02b807d00aa0164520814914b60a9452383a5149e214407c8a2f0a12292c3b98a1704761aac0e7c86714c505261528a47074a293c050809f20ea05243eb8a630d56073c44c8d7f14750a960358a3f00fa01ec03c805900aa015c2fa82a527de2902152c06b147e027405182a50a0501964248064854b0cc442480f9145e130c3ac87550fae1d9c152433180d628fc2fa83a5149e03e4517809d00fa01ec03c805900aa028c02b8551142e0cd47e093c90a06104424684c3145618d4198876714b641d43eb8e6e866326443aa8707066115460358a3f013a028c28180f9145e130c266803b14ad0e961f383a48a4b17c425b84af1e1e2a5a1d2c06b147e02740518fe300d63c1c33d823b14a6028c04f86df148e214407c8a2f00fa01ec03c805900aa015c01d8a411f8212341d28a430cce292c66d85090b9a052432f861b14b6172c9c587c928690e96523809d013e356423486230be2469c515423b948e01ac51f809d013e028c1cd85031486130c6ac84690c4608ec30d428587ce291a035c28514b601ac3eb907480d703e4517806b14ae1db47df428581f228bc0358a570eda1492035c28514760e940ec8a630aa2028404f844107ee4a4c33d806a874b47042a8417f91520e946f087fb02fd154651d8a5b097a028405189c707f2101451b8a63113e20843eb879c89ef0f747de44bd94b628ec05080a3138e0fdc2028a6310421f5c44c867b25250a1605080a3050a28dc6b58a5b10421f5c3ec8a63083622844494285850a12f45bf83ef09ed0a1645b88a1050a296a27bc0f9145e13dc52d877f06661f4442344f7a0ea1f644358cda897b21a46018a628913336c4358a368903476c8a5444782d601da208c09d013e38721f3cf07079319f43438cda87370274051849d0a0900a60148878871734f411a80ea866b290c194ca3f093a3f0211dc0fb04750c3e05b8ee485bf3c8c52142a5a0ea296a142ca6302931f6483a40f980f201ec02b807d00aa016407c93db148104ae25385e881f304ac07c8a531d76086c7c1411b9d761efc395943b0ac24f0207cc14914b61c3c13b80a10146208c83a811b0f5a03e443c4149825609dc0a4889d116e298c51d81d98142027c0c1c4050881052638287ed0f721e943d1883f107a060c17e855f066a2dfc6e7412b81420274095824f050904ae0958a5f0ed21d8c52d805700b201e403d807d00aa052450b81d91f050a66434800a83b328fc38280a1013a028c7e085030e22) (ReplayFast.packedGroup 6 0x1dac05f8af3009e2c444588a65135e339c53a8ae309722a9a074c85100d62c4c07480f50672195c31e86270016143c57140f596262c3c07a8ae3194629d4081811d90fa269c45e8b0082072144035800b161e02fc5798ae3194629d41aa8ad10166013c588822713a2040c553837f1bf60a72081c7d90ce219cca3485e3062e167436782a70fca10241e440f586aa2b44428806b017e2bcc0598671009e2c4458989d10b4a03d2074c85100d6013c5888b1306aa2b4405f8af3016627443c08ae301d22c3c2d2867101eb02f444d800b0fb232843d885e281d303a411380bf15e6013c45884a510be29d41bf9101154d03a642980bd86aa02f205fc0bf14ea33643be8b1514122c4c1c480e90206002c4f980f51601040e05f8a75113651aa05fc10325662b8c05f8b13023e2f446a58b00817f03d458080bf1c9a012c005410381ea2c0408e8e4d017f148458740b3809e02cc579810325662b8c1138b15061e1dac5898385161e0ce405f800b0a1f27cc580438582060e144e98ad0870b02cc579810328d629d49598ae3044e35f458a430f81662bcc08192b315c6089c58a946b14ea216c42e8633070a143c587429987ee4452081c22701662bcc58a88b101ea226c5878b010016393453a8389141203a44f98b1281d321445718dc51bf102ce0598a75009e2c446518b9515c502ce6448aa706fe02cc58788b101d21c9c42f40b399122a9c428806b06fe0a640598f6b0206226c568800b1afa2b8c315829d9c9a2c0214ccc89154e02dc009829919122a9c1bf830f160237ec571829d0cf6214403586f50a1f35f4568430f853a2c4c366885100d63224553804f162217d4a108ee113ca2b8a14ecb1319122a9c05b801310a201ac0278b11053a2c04a108ae31c56226c14c429d90a201ac6448aa706fe37ec812429ba7d61542027cf25009e22cc568404f9e4a013c08ec89b0015013e187887d0a1e0a7414d804f02390a76287829b053a2a3c79288b1161e2144035816315c50a76428806b0fb22c4c3ae829c8a1f209c58986fd0eba20243eb8e5f0f7e143a413c85100d61f64404c87d1e4a22c47708d1c817b214405e45359c922c5a05ecb17017a0ce497d8534817b4bec58b8ad11dca004c00583f9017a2c5c8308aa7078601ac5878a4d151e012c5898f8d14ea44c44318b0110122b8ca2f8bbc8a53025c049848682fb2dfc734414394ea19f453b404f81ea089c294817d0286013a40fc6bd1e7920762e2903a811b02342f6480ba6fe2d4a0dcc1b9161106b616081ac9013121c00392f91129050e0a1817c900b1c1c74d438b909a0e2a3fec085127a0c923fdc8fb06691f9e28f814c8fa7393c35c47cf8dfe50ec39847cd8ec2021a3e5c7711f851eee07781a08f3f071c63b479583aa17023c3c6390be51e1638687a8887f2a9c7068abc87bb0f7421f477f8e762cc23bdd15523f6201c4028a288eef2c8458592990cfa00ac58b42e38b8e0b8a3bacd090aa21ce23b7c6ed16251da65ff8b028ec7219c005475388220c5a084c3c9062d01567648716806b00d402a81088e9b015477a41d7806a01540eb424780aa00d412341f380aa07ca1c0c0550701023e02a8035011d0cde01a8055066d1d0601a8055111d1cbe02a803511c11c4602a80351341145602a85148df3015465843c5806a0f12374c03500aa2482372c05516b51b8e01a805528d9116e02a845a8b0700d402a85828d9301544cb41f780aa07da35cc055006a38ca35ac0351b091a9602a8bb08d3b00d402a91048d1300d402a881e83f301540fc428380aa00d4141465b80aa48aa32cc0550d710c7601a80550639191601a80551f2d190e01a80550d39084602a80350421022602a80350111190602a80351905031e01a8055018d18ee01a805516cd143601a850c8c6f0154942462f80aa453a310c03500aa4e7a300c0351e2917be02a89388bd701545b045e380aa00d483845d580aa3d1a2e5c055248d170e02a93808b8300d402a8fa48b7f015401a8c0a8b7b00d402a8c5a8b6b015441d451d80aa00d428e45b180aa00d483c45ab80aa36222cbc055006a23d22c2c055006a3b121e9c05507a5160601a805513b5157e02a80351965156e02a80352161155e02a8a308aa3015452a452380aa3d3a27fc03500aa3df2260c055006a3dfa25ec0351491122601a902288db00d402a8efa885f00d4466441d806a231a20ac0351195104601a88c487cf00d402a8b4287af00d402a88ee8793015401a88ea874b00d402a88d0873b00d402a88e4810b00d402a808487370154467435d80aa239a031c05500c50cd602a88e2865301545b1431780aa237a17ec05514a10b8601a805508290b7e02a8b3e85af01545a5420d95a6083456742a58382248a142c7ab0b12158a004c009165509b61368ac915864ec4562426d90d208ee3898b2a83e307c498c808283e31eac2c486c70ac6024c61041e39436358a045c76d0e0a022a08bc865022d07663168610839f0bf416b403d807a060e1f591d51cd244b20b3c0ed23a905264358ac8827727ac426863901e209b2089c4e70eda09545a740f98eda139c3168112814f187c81340a38ebe1bf42738c2d0eaa148c5d782070b0a1fe41ae40a18eca2fa41808bfa813f17e4580409d951a2aa203ec423077201ee0b391d480f30b0415c817102ce))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2af477384ab8aee2a9a252d047107e1eb40d2841522ae0f5a248c9c323a6109a242c1c91386179421643a18742183458c445993862b443588ee9088f2a9c0588abc87431f5c33d89c30667347456842b998923844588804b107a210c1898333151e1e2411582810e0a093c3d1807907720d0c241875880f30afc15c8079000e14f42a2844681cf105c073432581e21d2a164c0eb180a023213cc10b0aa1082e08083c8836b100c1f341a5a11e0dba0b0c46510421ce42b783e681630fe4649821b07860d3413c8ff3087a10ec80b8a8f0632082c58886ff1d761efc00687610ef22c4c57180b1036a0e82058c187034a02c40b0890f12160e7419b8bce8417061c1e189d1044a082c16483a1034a02c40b0890d121e242420a839b0dca1254389420b93a224cc498892d06ba1b9438984950416105213ccb1507860e5464b83f908b20ce4649834d17c6331c7f9843b001e09e4057812106491196410881b05a615541944459957a0f0c40784590cf631146bb91c116262c3c1fc83390d762e4c3428ff30ffa10ea22cc45923822c3a217c42f1231116655e84590bea119223ec0f91625119655e83c3101e324c1a6844907f22f8c6638ff308763e3413c800f015e0c9608783251276241a22cc04b07860d1c1fc843113a22c047b08c93069a2f8c21d821b1f92093c1008279001e0c4c547868911ba1bb2227c3fd0b0911166cb84451bae20621fec10d06e20fa60d985fa876314cc436427f868209fa1d7cc0f09ce1fe430d43a78ebe1bf43df8c36871319ec7148ee08287171c23485f90bfa04140a141f581d617a42f684b1090a01da046c0eb0119062e97d818b068607d2101ca910a4a179c1018730870b382c44c87a5075e17143d287a327be085448d84af0182186a1c0c4890db9062e0c5886f074d0dfe248871286d7020c3d24355a10a17b42f480e501de12dc3818cf28673100c0ab843c861f204c19b81a9887606a4221430d8652507a182c34d1fe60dc47408335015e403a17ac1010ab5064636a844303221ad2174c80709b90b9e17d86b885c721ac56142dd80c204fc7ab87af0b4619a441186d70dbe0bd434181dd06460aae042893c853b17c406583b084e73b441584039848a00e2138c27104e6182c1868df2852f076c2e04185816206140af429391361d8a13ac171077109b62d3806312d90956994856284530f9c07d8caf0651070601587050ffe1d443a784e509c2158c041c305010506e619e8cf8836f10041e441398da6110a067c1b9163d024606980db0ea50166199876700b21d3a035cdb910222e3a033c84d1092316426687d70e7a1e9412784be803b35ac8258ec113860bbc00e83eb00d606dc3df8b530f8a1f1c0798067030614ec59c837924a607b43dd80cf109a49fc2f8814b08fa0a5c1f48a390382159400c406781e61e0c3d680510452059439084bb08f611f400d85c905ce17b41bb80910c92019c23282ab027209d2033c1a100ce084c76193110c3508a607983d906d617c41bb848d04d906de8e7801c83570de44cf406b85de270c8258d6b252e0cec76087bf16a61f1476b80f30122113c04c86091c1900766b589c3003a01ac1ed818b05de412c94b87ad10ce1d220c5c5c723aa05bc862822905c501ae00e904b1ad60874999402d87da117422c8b6e803b007402882ef1386412c6b5802d027a32dc3d687bf001100b682582ef1d82270c6b58509020600243d68879005a0fb422e845916de4baa00ec2ef1386412c6b58131003a01ac5918aef16622c346b38d5f091a2c6486d85c701de2d4c01688db16c90076584801d163d01ae6b5813100d62a845568faf18b22a92035c131023e412c035818b03562b9c43381030a122b8a0d5d04b03562ca443381030a122c5a0d5c7d91ad6316410e81111609062e0d58b2480d7270c21881b713ba2c7457492a9160e16946888c4b0316459403587e1097a089e0d385fa80d717ec9ba8f5700d506de4e187d9036e4fc457089c50bf62efc619934305bd06de3ec89c328521f64177904b138635ac4f98ca10f5a4a5c8f541aba09635ac0818e690f160f045bf84b7001a086c11b80eb0be2032c1a8413d85de3112098c6230b8a202c2e2813110f217a42f68b7f0956158407287a9042a213a098c70b0e1a03942f6411d81de02f2014c3eb0051040e37f87bf0e5612dc0be40f590de067c1748077152a159c37881bd0ad217a42e480eb01ea48946118d8281eb1bc40de819f00ee0ff4078813d07ea33443ce8ba51d7903a62f980cb10921cc416e8878817f21242f640bd870604c205bd03f120a0f5a059c1b7037e0542052cb19080a1b3445a8b15064211040d580a50fc21f7c2cb40a5864210145eb8cef1e560dc476885550ae20e02025c04b113602f2035c1a70e99013e3ef83e68097002c428806b009e012c5478b111dca02dc0528aa715a208ac3fa40a590a214d2025c0b30016012c5718ca314ea03d458780e90ed6089c7268b010c5637ec273826704aa029430881c705261b1c2c892128167012c5718ca3023a29d2025c0e900960d5456880f5161e002c428806b017e2bcc05986710ce6013c58889d102061a2c346874082070d5456880f5161e03a43b581031f3a29d40ee8851189601aa081c00b01ea0d54074876b16023b84382850b110e38842fc40f581d2) (ReplayFast.packedGroup 6 0x161c14287a515a230bc1228d27105e09a458a8a8f17da2d4c0778a748077072c55389c315a202c455e803b042202843bd4057a8d2029201dcb1913862b440d6805703962a9c10885f5101e1b3489284051fe63d741b8824f00f62a3c01d8b1302f21aec153862503622b8c0b985968077270c568805703962a9c0588abd0422176405086cd13a2044c57180a5162200ec92f84e906862522052c49d193617842ee80d303ae16d203dc0a10422012c4e18ad103962a9c58c8405035a0dc407d80ab162635a43829125049e219413b80b1157a17d440792fb014a34743eb807b246e12443c68343058225220e5c9c303a22a3c0e5825516260c043a18b188603072c1f0914a84ab08440e88a8f0bea02844e18ad10e0a0f843bd92fb18f22c6405287f90b9e34741608e110fae09520e8c30d162207440e5cabd10d2072a0e8c301162609dc1a389c315a206b402b85d906760f8443b809906c6032c1be93eb14ea03dc0e88c0d07ee09cc3c7871511f2069465683e683a30744080812886030844050811315c60c045889061113e0c1c4b080568603090c3b08eba84230c045538311162208442a68f0f1cd10c461088057035a1ebc65c4211865a1eb402b8b0113862b440d68311162208448a384450e2a3dbc227432d86022a9c4ef830686230c04553830d8d621efc183cc4118890c064e18ad100ae08440d68b01228e02c455e86cd06e243fc5cb83010a9a45348ed8307205a244c43a889f163220b41e483191a010c1e4e18ad1035a02c455e83010a9a476c02b8b0104223fcc1b8810b21fe451c9d68307163220b41f38e6913a22c443d7872e860f015c4e18ad1035a2c04180821106e2042c8a3889f08b22c443d7851c8603015c4e18ad1035a2c041088ff306e2042c5cb90ff228e028436689d1065224540f08441275a17044168d971632227c3ba8d8f16250ad60d783e88423270c15a889f0421065e0cb809885db02c455342b587ee028415a889516310ad64e1850a8423142c58c41fd9eba25bc0f281fd0bbe157c0448715079a17520fec5db0d2a16d20f2c5dd0e2e08b42da405783ca2a9c5798057163202844e18ad113be452c44f80b1157a12041f285670de21bdc31a81fc83cb015c0e5c32f1631015e02b8aa703ca2d4c0e541e59dca07945888af300ae2a9c079807327821eb4699809880af270c5688405035a07945888af3101e015c05086cd13a202c4a348371157a03ec09091d503ea1d2c30e883518ba186458984eb243107d6039863501de17cc1c384ba82430dc41e091db087a0d3419c854d0242061c18641e593862b4457981e5154e02c455e86ff0f7e39a41e091db069612dc5cc41e58f7e072e6208ee4835b270c5688b1523a62af405884aa80af2bcc0508057162606b434f8b14835b270c3188179163206b43eb80a122a906b631880a10e722e3439d84c3151e098c0d6934309aa27444e18ad1014218c458c81ad0b622af436686370806190c5c88a75009a334424041ad960211a4308417995a2142c3ec8d1d0e720dc441a85f7160104ae075812b03e903d652c819f01e61144223407b8fae3efa02bcaf30c62270c56880570eca1db458a8a8f02f20fdc03d405795e6015c07a81ac80f701ec5268ffb163106b64e186310142277c2138879135a476c21681bb128d03d64e183f7014234e4580863101ea21f42138705125e06b44058b9714e906b642681ad01d503d60508d390c622c648a5889f01ea0c0438f85f280af2bcc02b8a8f02f318c4050869f162a01ec8b58b1880f7270c56883210142142c52684410782073443c86f30f5a0ad202bc9c30142386458c850b1a6a015c97d830080af012c4e18ad103ca16e458a850b074e1c142d985af0b2a028469c86310dde084421d831300f63c14188826b1006023402b817880f7072c4348abd23b601ea108c70513862b441e088790f5a208c40c84390fae08446b780ea84232c042f6880b019626cc53a41e593862b4431880a10de61bc40e6889f1632142c21e83c123aa0794045408d81d604ac046417f874a417a050c0a116320844434842081430c1c58080a1042222a4176867b17f61dba050c9c315a2084445485e50b720cb40508a8f1626096c5f1817f15790e8682384cd0e7217fc3ed86a48423270c5688211163217941838b0105da19ec4e8889f23ca2c4c2fc8bbf09a616c497d8abc84232c5433d89c315a208446d98b128423270c568830716020e8433d8211109231c2108cb150e6a270c568830716020e8433d86cd090a2bcc2fc85fb0986142c8cc8d1d172e0434416914707ae0e7489289291232093c10881e10eae2a3c13284410ec208044098715162112164e18869157a0e841768df3060e2c0497d86e10a1617b45cb8a7506170e1c0724307860e270c568830b154e02c4210d1d315790c2e2bb83078d562c645d489c315a21aac58c840518de1aac58c89c315a21014354837b074219ec15f849085db0e8433d83f70392121404b830b060e0bb42108b190d9612461538b130e0a48dc2b14421890a2234210830193862b4455e80b120c22a9a176c48507ee124444682ed15c616e419680a1151e2e4c58942ed87421214248888d0d562c043db8b1108422af44e18ad106020bb41fb867b13a213d4663810d0216129425c8a8f0ece1dba25cc9c315a2)) (q (ReplayFast.packedGroup 6 0x21a455e83db02c238441088095037a08640b84211827a2c4c382880f00762c3c02586c7244e022c195929d15c636641488e23189505e609e8b130306075c580820f0422075c580813d1626060c107804b188a0f6c0b08705101e00ec04a81bd21ae05c40bc821989d21d645d0829526e10846382803b161e1b1c04585910b122b8c8f787a2841f456426e41d7830604f4589803b0bea1b044508299027a2c4c01d81830bea1b044509115027a2c4c01d85f50d820dbc127841f090e163469341cf845607da0c1c1cf01722a9c09e8b13037e028458c833f03062c0401d8b0f28a221a455e83db0862274458a8e69162221e48ea87ad0302519424486dd10321f7c5c884bc83a312243a686dc839f04f458980a1163221a473f8abc830704f458980a1163221a40c18abc839311ac23388b7039d06fe09e8b130cf6028458c8ee5027a2c4c01d867b01423b840c1c3db027a2c4c025803b02c2060c27584e902e1060e70887f90e0a186c07d8373049e1d6408b87ed037e0eec0bcc793252d05c6708834307720edc0b882bf1e09050e382814282c31c141fb80e7028731bc432413d81722a9c01d8b0f13a204f41ed817915e6050c1fb841b01ce2c642b6836f04c2098c0b0868d201213fc8e181ca82c30fdc1ed8dcf054d050e0bc8af300762c3c0e48b15030604f41ed839501722a9c21889d1006e384458c87f90fb2050c153873b20120bdc7348b1128d23d5c1ae894507a2104c5c6834b0bd605820a1cb19162a050c0e5ce691621050e33d87d915e600ec58789d1028630d457184c30c22186c31680fb14ea174409486d10da6181c40c41c99cfe04f20c1c13d1cfe00ec58a813d030606b416c8b18835b0f6c450841b26a6224c30989ce830705e45798b0100762c3c301813d07b60e5405c8aa70862274415a82e103062c644508bc316221cec31782f707cd060e580803b161e10c415a813d072a0b849a1860313a237dc16f873a82f304f46b58b151c8a2c643ec803b13a21cec39c84c302f22c0477084d320aa0b7c2fd417980621cd400e813d1c8a2c646b580b90262187c0b982a707ee11c41a186111766071c73a41738cf6220c69a8618828712742d28bad0e2608ac11685dd0a0a1ba42919254818f4fac0634037914232eca39803682671f6c2de4031806203aa07ac70d0e161e842c485870432232205cc0f5005203d43828c231632060c0b98143109e1fe4622870507d63844160841701ce02e4099886482e700ec5878b010e9637da0a1c33b175103d66118b19227a2c5458987d901ea2e3454740f598462c6407a8b111c0a3b9207ac37718462c64772887718a101ee3fc82c1115d00c60a1846901ea0bbc568803107ee01ec589870d003600ec58789d102e62a9c052906124962efc588888b162a05e455e81ad041206ec43c93c10782153421e843b1ec20a5a0ddcb5310de0f620d6d0610ac622bc87087ad10de1c5410d83d882f30b046208c91017105ce0a1846901ea0bbc568887d00620fdc03d8b1300762c3c4e88b7701623fcc55e899311e60c5c16092a323ae229c58a8b1128a20cdc7ab414381ea0bbc568870d00363aac55380b1073e2af207acb1900620fdc03d8b13007603d423490290e3903d600d8c450e1a0e7a018c03b006205cc8148ee101ea2c6403d817910d2050c55e41798e1a00ec5878d6b0f722b4428587a90f4a21e42c58fd1078217a43118e8114e905ce07a8031163201ec3868173162a35ac3dc87a50fae0cca0b9cb19101e3b940a1cdf31c2243cc98983e5002d03d601882c1188900c607a8aa702862af403d8b130e1a0cf47058b0100620bbc56889d1177e22643eb863a82870b0470640f580f62c4c07a889d162a0bbc568887d0e1a02c455e83411be6384470587d7101a0f0439c8b01034640ac26a839d10d903d697d9061157a03d455340a58f7e029207ac0b105de2b42052c23d278212dc00640318062384487981c30332005a018c03100f600ec55e80f50286222405241438b224c4c36340f58fde2ee2052c2ef20c20bb456840318e1a006c1428215041237cc55e80310b121e8c0528893109e0bbc5a9886f15a20f6417640a580760292018c70d00360a1410a803b0062029670586c0806337cc55e870d00360a1410a82bd00f62c4c01881c3037a082433d84dd11262c0405287a30a9601cc17791d515a237445c88a0f14ea34f454740a5856e0bbc3e28b5310de2b4407a81a080f71c3400d81730ffe029470c8285041e0af46938751253a137427689f725c201ea052c1730ffe1c3400d80a50e1a05cc3ff81790b8a0fdc6c781ad03921eac15e8ba3054a05ec261803b05de2d4c4378425028606ec3dd41c982e61ffc386801b0b0e158c2768fd1041e0e9c3a8807b80f614442f941ad9c6205ca0bcc7ff0e1a2e1c159821510621ef20b9c17307ee00ec58c870d003605e41cf8ba882f311a481485f9110e130c88f41739632012c01d8ba9068237cc16092fb0fda118c460407b81961c34588801b0ffe01ec70c867b050a083c15e929d0eb21d4426e84c309da2c043b68a8f1af22a9c19285fe80f71ffc386801b00f6029614281c9041e4a748f6407b80f62af43ff80a115a24ba405887bd154e03c45c38a75199211a2050c8a11b1d01ee3ff870d003600ec5878df317460b041fb841b2546) (ReplayFast.packedGroup 6 0xb4c64d822b0a46175446a85a527cd01260108aa700b22b440588abd0092475c58a404980922c4443e8021154e0164568803b161e02c44e888f313260254589809f0dca0f3c5bb81db069a40ac221830f031e205c39c85570db5027e04a8b1313a200ec587805915a200845538049162221f405888f3132651a45cf81c707ce075404f813d9fe21b6418b818f079e0d3204fc1b103660dc204ac9d100762c3c02c8ad100422a9c0248b1110fa02c44798133151e23a44b1899328d2025404f852f02f604043d685310e2504ce1158d211af20d2c0c686e4813f21f402c8ad100762c3c0108aa70162264c4798049162251a44e88095013e2b8c080867b1c320fdc5bb83170dca23c424d855c82031b5c60a88f1062d027e38287ff00422a9c02c8ad101622af43b6808b24c21d3c2118b010986430c70c409580422a9c02c8ad100762c3c4e8859d0b4a168c571831701162ddc0d1840107cd012643e805915a2008455380b1157a475c3df88f313262c540248095162501263df86ff00762c3c0248a8f0202027c2d28ae3069e1de428b8af282031efc0108aa700b22b4401d8b0f01622af44e888790782476c1a5834d0a9a086c0c78ebb062e1de4169831f19ae2b8a04fc03b161e0164568809f0dae1b7c18c81d507ce0cdc7ed409f80762c3c4118133104101260108aa700b22b4401d8b0f01622af44e88dbf064221e41e091db088615340ed831680430164568804b0042059c43e8101151e04f458a83210422053419d809906ca086c1c98281023e093c12d8b1302f2459c02481b90ff21b1404f417982022a3c02c8ad1027a2c541908021029a026410d828104b62c4c0b38b110c121c5438287ff187905360b38101151e084402c8ad1027a2c54190804b00422af47348be3198e0fe40bc8a0f049e03ec2208a751626073438287ff1a4e3a3c3a8823f029904f692581668203059c01d8b0f027a2bcc1a3805915a227440f881010bba178433886731f4e08f41e08255087a10ec66e81dd162a037418f87fa847b07c408088790f5a1efc3898b1083e3059c1a3805915a20fdc1fc8401080610fc55e833b07c22af443e807d057e264c782856d07cd040609e8af300b22b4401d8b0f02ce00844e8837101f604041e08f0f067210f421d854d039a07740ed906114ea22741be8e2502962c545718043063e170424e85a50a06172c9104101827a2bcc02c8ad100762c3c1b880fb02ce00844e881f1157a39a48308b11113a3bbc24e8b1515c608f442689eb02020df40268e25029e0734316843d275a2c0437c8ddf07fa0f9a11ec13d15e6059c0f88abd1cd22c4424e8ae320c2227458a805915a200ec587837106de00844e8836926724b7c10d8a750e9636dc0ee80fd24c210f458983c704c21a720f8c13d15e60164568803b161e00841a389d1072a0cec04c92df048629d458881dd1dde10f422082cd221e0f4a0b3c04b007601640b34021809600ec02c802102cf3114830919b11810086065803b161e04f4579805915a207c433886730bc2123411e8b11093a09143d682550e2a086c12b833b02ce0d8c13b837d14ea07740978ca50041095e12287ad00b2032c0f8803b161e04f45798ad10bc2123411e8b1104aa1c5433989d1157a2f8c66383f923aa423c7b780ed0d3a03f453a42558f8a3c3a122c13d15e6032c01d8b0f00b22b442f0848d047a2c4424e8ae3188221e455e83c106be0d6c1b08be307f2059c127843d087607741898ed914e908f63df8c4110f20d8400642198e2a329434e416780b22b4401d8b0f01962a3c0b3821110ea0d8c8ea889d043603b458a8a7517da44ac0ee8e428423016456883c107c22af450e9061113a2c520b3c04b00b20d7c0b3839283e304f42ef8af2827b00c4025803b161e0164568813d1602494c53a81dd042217c42f681d7091a187c58881f120a201446208879188a0f043898afd249605ec2218b1516261e0c18988130642146c547421181e600c48ea856b06b63a9209ec21101e23a5c09e421180762c3c01885f1091a075c0f88c4127823114258856124962b8c0bd8b151ace2c4a0f8cd1b1621075e2f88525096e1ca49e041c9865225a20e3c7db1d9506fe3868674837b06f447b8fa701ba063446c41bd92020f2481f82f906e9060e28f8bee82030164568803b161e29d40ee804b07f227446638441275a10f407d874b02020c7c1e384890dba19ec7ef417980b22b4401d8b0f07f22fb2024c05915a200ec5878321193e086c11e8281050e095c12d8b1312922c0434283c911a6012435c816282e3096c35c416181e24b7a09ec05915a200ec58780cb01e2458453a4111a062128205cc43706dd025e07584b713a9025637e87ff02f626b43d282c124ca161c7ee8fd10f9a397a02cc13d162600ec0c181d71602083c02c80971d71016602c813d1626060c0eb8b01041e2c640888ba880b3025458a88b7027a2c4c0c181d71602083c05c8aa700761c143f687b9008a448402c857f0b1241747828abd08320f6c15c4095827a2c4c0c181d71602083c01d81610e0a025436384eb0b2207c494e4095827a2c4c05c816100961c140c181d71602083c58c880f17520f6c04a8419037a071c72e90d702e2213449f81c909d21d541c88f870f19058609e8b130306075c580820f163206fc0bc87d70e0a))) (q (q (ReplayFast.packedGroup 6 0x169436e8f350395029e054802b013a2a845568aaf1abe2a943eb86ff0fe6029c39882370ff21844427867b018234440b98f3a815300ac04e8aa1155a10fc54f8aaf1abe2a942d28a8308b2058c92d848d0fae1eb427e86ff0986029e5a087a325e215842348211109d0276054843f153e2abc07f809d1506010c556825b19f90276021802b089e10fc54f804d0ef229a40ee812d025e03ec065809d014e2a8c3338cfb0cf6035c30a409d8d9a2a9404e85d7285a1b7207fc0a9008600ac21f8a9f089e1b3428980ff009a29a40ee812d025e03ec065815b07ba0bb20adc43f153e00ac30f8aa30cce33ec33d861b01af0ddc3fc40a9805610fc54f8aaf089e26e405480ff0ef20bf4316861f14d22a8c0ee86671e4210ac67d805f0dbe035c33d85950b46149c2e084df0882110c1fb83c50782226454e880d1c22056a17ec6cd154a02742eb806d09862a8c29386390b2a326453440ff887e2a7c55786cd09ea1c3c55689b900562a0c190845b154a02742eb915b176a134c233863914d207745f68cab06a614e407f86dd1fe20f1417e8a3507a5119e55286cd013a2a8c17686671e4236bc2ee91110faa047c232cfc91e4d116e21f862d018502a6015844f01522ab421f8a9f155e2a0c1908a83001a086c88c4459950610fc54f89ef155d02a621f8a9f00561de4296859509ee2a8c333806d154a1b7c0548fac889f123425a8dd9154502a63bc86cd212a4054054852d09be01cc59d873309ee08dc55187f90a3e3c840658bd8888f21ac54e443f83e2391454e405d90361554410405b80ba016a086c61f021908fe0df823e83af2a440eb40178c9a005a00cc64d0031109e3268d54884b19342a540218cc60082211c65f004105de0bb802082df05bc010417582ea0082210c6b70041107e353802088371a8c01044198d42008220bc54700410fa6359802087bf152401043d58a860082147c28f00410ef62e680208777171c010405b80b614520b9c5c902e50006000845a811302242ef43b58c5a0ed21dbc02508c909e689b872e842321343cd410d82760842048c10d04f1004631880108047008c04842418b9e09021d6c0270d390e4e012865a83b31af40ec411d8c72047208dc6ff02350e463839236822f1c1408b438f9096268a1c6c70510c907a63bc81e886ef1c0c8fb43678e0a468a053c5c5014d01e6160807886bf1c246074041a79e01021adc6fd08f10d1632e802086831984010433d8cca0082199c869007d09d607982748017002c3bb416580160592093c00b024d066e005819a8013002c004432d80160eb2195c00b27310c9600592968623002c6cc430f80160e4a186c00b15310c2e0058b20860f002c56d430180162302176c00b0c8d0b7e005838e85b3002c1c642bd80162cca15cc00b15d90ade0058648854f002c58542a58016192a14cc00b14fd0a5e005878a852b002c597429380161e0a148c00b16510a16005878c84ff2c6c11986de83b3138c0ec403980721d3a13ac5ed0be2187c872425789ba223471b425596e606fc15f80070ff213742a285870a3e186a126c73b0e723424131855082b70d0c13a405584c60984122827909aa134c1d283c912a225b448e85a710324dd4372805502b6128406880b4848b4fac3ba423f8f4a01e43d1423d8fd20e944c7420f841e2cd45409253156608f406580ef069a1f44674423d903a2a02107ca810b8a203c107800b07aa4e3c093420f95662a0440e80a1819603bc1b3834c8093083c050402b80560122119d48f15a908464f5823309be1e7c5d941cb83b61e52009c6110f3e185a005c00b0026214443481cb007507c6015886b0091072e0158049001621ac00941b9959e34fc53641b3873e09bc91b418f959a199c569400ba5f6002c67f8293004106363c989b080b3212c02c418b960a448c5734173968217a20b1ca9f1542058c541400ba68205cc0058867004105e640686e682e7171c7b3818a82cf05344cd93a304990536386827e81630f7c4fa40598e161e5c0b583bc8097170422193ad079a042201fc013158d00ee0058b3680630c2c90e402180920084553805915a2012c01d80b1157a00c458887bf007e4a5a04bc21b001900fe02c8ad100422a9c0588abd00622c4401f82c10f7e1bfc0a683c123b60d2c31f809704363aec00692f11d4e3ba20a6c031039500fe02487bf0dfe0084553804b00b200ec3d487a50b163f44006872b04360d2c1e08bc310522302018c03b00b22b440258021154e01240588abd068a01645688021154e43f40588abd0f7200c42a691dc8063203c018803b161e01645688021154e012458c809f13a217540318d2112da25d4547803f14ea142c0a6403f83ba16ac33c803e829b00ec587805915a2008455380491632027c4e88317101e2b8c0a68167039226341e4416780922c6401d8b0f0d16221c6cb87e308fa2c020a6c04916320164568803b067e1aec23e8ee0813f0f3c5bb834d1106410a018c04900422a9c02c8ad1009600ec58780b1157a274404a8af300624bec46087b9013e12344ea409f80b2012401d804b13a22c3c5688021154e2c6404a8af301622af497d88c1101e1c5c389822d013e23c42cf8d7b13c61b5c27e8a751602130c3118172813f17543d98b7703b6260c20484071f8a021204ad0091dde2e3c24e8bad172a) (ReplayFast.packedGroup 6 0x13342648b3124722a6c1908a4d03520b9c27c8cfd050e093c10d814d02910b9e173882089db1f6c5e744eb953628446c58f2a89cb0eec2708fed0042108c2b0923e89c30eec2f685f10dc215841a244df890a12dc94644d98d861cc206fcfa701bd135e34183e6836b10040da430596ee0c1226ac0770bda067c43c40758d7e137440f861f26a20ba4997812a809301d403991d516a61c141ed80488997129c40244bf90f20eec8ea87c502de10fc2c483df01ce31aa25cc679095f0e6c4b944ab8e2a2bda1ffc84b0e1a1c2c1ff44a587aa1ea2248c16f09163aa40bb448b87be1c2c3d144678c5a01346a284668093111c1ea909100420d140e18048890f19cc33883d10736250a242c6fd1aa1120615f88070f4911f6684873b0e72098c2c14479a6be26ec003828f083e0d12227c4171376113a027c7e1009d111e3828801088d0d9e1b387a288e3130c80d436787aa01da024c00723da0d9a01bc049006e0a52235c86b007d03860b7845103420a3c07083df0041119e3168e7c88b739a41a283d516fd11660b78422889f0a3c20b841b0689038e1f780e2888f105c3d1443f82de0082175d1130d0e16947ff8c4b18ca45942fd81a70e9a0bac25e43dda3ba08721e2c17708450ebe00d870709d21fe4245437790f20d842f8436d851e0d121b5c7031ae50bf638084af0e550bee2e28f36859703648e38d12843f10841f48006838f19cc8f141c1868a4c8c01041898c7230720b9c709262d04260ed81d5021105661f0833b06ad027653e81dd163d01b60368159155101b604e8735087e2a7c4dc802b02e62a840368aab03821d943b68aaf15060b2c0e38aa50bae130c38287ff1a4e093c150912b043e062486487130f5a0daa0c4c5d7031230546d68f2b0dca365c0f541898bae456c2ce85a309b2255420e8329015e3ee40ed866b0312064a176c08304de1e943d5801b0f8a162421241c7813a05cc55081c1087e1db427380c30c5a1c140e38f870c321fe4a3784dc859702740b98aa1038210fc3b6867b151a139c061862d0e0a18640e3c0fb022a0dcc9088c74838302740b98aa100561c143ff92610e9e00bc552406d8056027421f8a9f02e62a843af83a71546199c0e38cfb14d2070407c804d00da2a920e3c02b02e62a8404e83a71546199c37e875f087e1774246867b151a139c05187550c5a093c061837301f60eba07fc66901fd05ce21f8a9f013a1cd44dc802b10fa4f3c55785a502e619ec341867f151a38641fb825b0f5a3b440e38aa30cce3d2c33686df03b6172a0e3c09d0e0a1ffc0e38e0a84b7335c65083190d71071e3d28879258a1c920b9c43f279e2a7c557809d0ffe1c1439a89b900563444625866703ba2a8c5348163154a11a440e8e0b0c46202c16587a5168208540724163989607542d28c1500563cd443e85d70992190431086b905f636a20adc4d901ba23fc4ad40d797ae058a05bc5a51896035c60a81d502e502760ac8aa9279e2abc04e8aab087e2a7c55689b9005602dc05485a50fae1f6c0ad80fb1a8219ec2ad80d7182a058a0add3cf155e0274555843f153e00ac0ac8aa9155a02dc6af8aa51e962a8c23489b901521f743ed85a509ea056c2618ec70a06071c33d864f0c2a188c2e941c78b4a312c06b8c1503aa335c3d88032816f096c05b802b02b22aa455689b90e761ce40e381af8cfa196205bcaa1005621ac54e815915524f3c557809d15562ab44dc87db0fba02dc3418a8d0cfa193c1eb8231038e2a8c39e836d04c23c842ee84971f4e105205bcaa1005621ac54e815915524f3c557809d155610fc54f8aad137202dc2eb84d3044604440d381af189d04463ee87db066e0f244a681110e261ec440881008447175c26987dd1e4236bc21591111f92204424483370446107205bd3cf155e2ab43ee87db02b22aa421f8a9f00562a941188aa31e42199c2158cfb016d096e550802b10d62a740ac8aa9279e2abc04e8aab087e2a7c556887d22b62a940e387390aa61f5c3ed823115463c843338d410bba125c24f842b0cf60cdc1ce890b12be06141d841c7805621ac54e8aa1038e056455493cf155e02745558aad087e2a7c4dc8aa501a22a8c118c4690461034679086670bba125c21584d704aa256c4a980d1074a1b945cf41c782b22aa49e78aaf155a00ac0e384d50f5a2a9412d8aa30cce017a12dd09323b9095626b895512b6107412f83a48463424c30f8f6723b64e8c09541738792058e3728cd682b7186c5d98bef0cf62a846708a6882b300ac0ac8446813b4f3c04e412d8ff201ec3078e10813b02741188aa8814f1cac39887791421027621f8a9f155e2ab44dc802b0d9a027455085a51abe2a9405380a90fae1efc096867b1a221b7433381dd1546188c534412d8dfe1e943d1838511320a94978825527bd02a62d28f2b1032208418c80a90996035c34183d711ae04b40e581dd209a4f9a096c6df237203fe33585c081531694410831926ea3cac28184fd209a41b409640a7887e2a7c557809d1542169401580a904ee03fc28184fd014e4dd4410904d20da0c64096cc4b0dbe1a0c33f866b0065029e04e87bf0dfe1f5c053891b0f4503fe015809d15422ab421f8a9f155e357c55284c3099603fc3df80a681ff16944dc937510420c6406b867b0d0635641f38aa30a4619b40e586de81af)) (q (ReplayFast.packedGroup 6 0x6462e8011019601c443381608033007c318800b00322acc59a810d00e217b42f9848d046d0066433801880e33fb4038819f07c6360c0954071a3aa1144038812a8033007c318800b077617a42f684a71fda00842118417083e001c0ac8019068620e200fd1c10016007c028c32d00760144433801080a30a645cb82a6803f029400f85c518ba18742f480511cd21bfc3df9085096e067c03b82db0f5221cc21240518b8a17a4065805100160b7c0b183c1033e47246c184bb2352374409b829305fe0d3406141638b8a0a2a00fc0a500162d640b18e690782219c5598add15022bbc5869431212e041401f8373213206d400f841c82c7002c5ac80a502c6219c5598add16562a0459a8b0d021a50c4a348353007e041420091db079232bc2a6831682c7002c05291d510f206043d6886715662b745958a8115de2cd4586943128d2352c1a9803f0802161435c85a1103105865598add282a2b22052c00b002202940b08e68814b002c00880a502c300640ac40a58016004443a91d5014a056610e810c814b0eec21f816f20a248fc21140198776476c2728b7d1eb63e2c01040118776317420c8fed0845002e00c800b00560f84008801590d62ad2008c01907c200540059253005647a400c8f0f014a0054148800b249600441f0802b215607c409dc02b0cfa26f45628ab700cb0e840b140118022277a005c0191e1e0054929800b07e20f84830830100ca1f141dd83d5068a008429481c30fe2085a005c0191e1e002c00a9253052203c405283f107c218d42858011059217cc6629051050a1e144c58991043a483a07fc5990cfe1b7202cc3bb02d617b201fc86715de2c34264868f0bf1005600c8f0f07c20f0401f802b00b203fc849812f002a04ec4b2412f83722b4a00ac769087a077400a40ff80320f84357801907c200fc92583c11e1e01640ac812f280a25945ac802b03ba110c20183f9156e35f4625867f01fd05662a681590d5e2d64015843b087a293418c831f215607740ea81db039641b4537848909da140c1b78a7b09860aa20accb1f15b23a0453e413b87f201a2097d36515890166197803f807e00641f0840f07820164433812f1645016601f90610602006478783e1081e0f041dd83d5068a00840e181550a120abc993812f1fea21a4a45843c807f006402c8f0f07c200fc433810d95ba043454040599e1e0f841dd83d503820162097cadd1d022a02086cac919922c3202cc3bb0be2138477b401980b203c40eb801902760584086924b229621f41b4821b0c7221e42f9921d0f5a123438d8ad516362c9c54992bd28a233bc1408d9705f205c2086c01900b204ec07883690436075c31c8ceb10f217cc1dd87ad091a1c6c6a940f3867601f44068de480b304bc8a591d501e621e43d68e69003201640ac810d0be2123425389eb06d2086c38d8dfe825f475407988790f72418400c83010c6204bc2f64159909a08d4075412f909a03ac10183d8816302c4180887481631f4443c406590ce052201ccb590d021a0c33f828915ba2a0459881dd1af604a409780fd09f20b5c39e401b8cfa1a0458640198036006400d914b005639a443c87b90f5a41849298039065603ac23481bb07160824103821b050a019404987150119024e5728b1b00ce2c7201cce6910f21eb400d914b24a600ac2468039052a1c4c046cae7160a357c59240399cd221e4872847b20a205641464019a29600ac8ea80f310f239a4046805900720594385847b1c1602c4906809303f600640d0401b9cd221e483087b9060200448ea80f30f5a006c07585f10e42358c246871325c50ae65738b270466312a008c0f10c6a4e3c00885f280730adc01c428b8bd221e4872847b05150a563898b1a852303c4173408d90f2475487280f302c900e60b285ed002311fc872400ba0c2002c44f803b002209d49c74011a0c2002c44f803b007218c4046801b07e20fcc008827590ce0eea00dc01b13d64754079823586d2080e1b28235061d00e6830800b113e00ec101803901e647541f08f0f10ce0eec0b5c3d5038100fe2e2861d1d560b2201cc89f0076219c1dd85ed0be21b848288344801710a48308203060e0c040b580f10616418440e82a700160f8478783f110de00fc17382b9007217c41c78274807321241c5830d050a283c14a817b0ffe00e213ac02b170e357c14a400b81e20a4443c87ad001604ec31c83570be6086c246871a801721e4078881d054e002c18582bd057216941d483ab109a27ac2f8905108f60a3413a43ab8f5a0af40b08dad06190ea615c80f1103a0a9c0ac827597060a520b5c42920c20c0402c816a821b171413a810d1d4905ae235802a8163084c1d58c7680b30f8419d8c4100fa47543e387c5016207ec079830f034213c411a80eb00b205ac1d485f11c16129c15b4429a49600ec3dc8c410665056692980f124960cec0ac81610852467414289910491143e99e82848a170e2c9c742039cd202963df81d7014a0f84787836104060b22284c7f1236513de10685fb159d0b9e2588786846f18c40928b2b227606a61dd83c1069a032c2f984b123b60522092c7bf024a2bbc31884b501d1049673483c10f7e270c56e80eb08d20eec0d484fd0a0217e42fe85950cf6049421e844306422a6c11b91df081d04960e6812524de1bca0d4cadd0986) (ReplayFast.packedGroup 6 0x44007801f017200ac0998d3f00e229e2088c5f909a6044415a81d5189d04ce00781370016004463e8133005600142fc806d003e02e48ad8395028a051c0fb8225029b4fac04841478016003c01585f909a631f48ad84f50bb2058a0a2c071190d04de0078011000a17e42618047003d04ce008800b001e00ac00285f9098601b400f80b909ea475c4f08b2715b243f40238b2d176a05140388a7c808f13bc01580470ffe1c146938c8d05d90016008800b003e003c8eb806d005619ec10680cf017219f4341867f160a193c0238b0727d651a44e684f507920f9c1eb894b0266255c08087150e26086c112852b0e721cf43eb824f029a04dc002849504f204241e791510dbd04de4e684f50bb2128420a82dd015a29cc38586391bca04aa080c6e50f5e091c5bb81db079e1cfc8a04047970e38640238342817342ac015404789961514307401f8022003c8eb8395001601b401590ab18fa051c00f8ad5159e2b2c56c81f722b6411c6258fff044a04da00fc1470016004400791d718fa00ac855801f15ce2c140328b26803f051c0058011001e475c63e802b215601b487e801f15c22c2422b8f351a221694625811f0cd604040ea83350652254c46b804701722c1c19b80a881731c141cf84730171011e27e8503091a011c2f880cb1af102e639a84c309b6349c2bd824f0172208200fd0fd23ae00ac2ec85d722b602c4261801f00ca0584574816589a6058e87f810b022209120b0c02b0e0a349c1cf824f08e634fc87f810b06de180420084350701007e57590471e6a132419485d5036a069400f41478016004400791d718fa00ac855806d0cf60834067864f0cfa1a0c33f818b15c243f42d286df03b6051c58380a9066e0ca40acc7af199d051e43e8735170e386412d83a3197d04de0d38acf138204bc08f810b085e077a058c1db0cd631ca00fd0ff0639003e00f800f01622b24595813710d60eea09bc00b15662b2456e83c3069a032c09b861f0bd904de0058ab315922b741e18011069a032c87e8127101e4bac13b8b23161a21ac22483c313d217642f68639150207747c683cb014209ec1fd8685055502c613a80b1001e0cca058c01f0162187c005800f0bda032c10e88690f72282c54e40b190ce002c008800f003e176401c93891796087485488690f722aec55a8ac110f217ec04f90fd078203ec050834b069a07340ee8d87019608e4535403990d24df2007c00b002200e41dd85c501d640a40ff80b1156627a456e812716462c342eb87b910f206fc1e087d70fda1fc41a6877f1662068c7e4800f0aa102c613a8039826e00e400f909323b6410443c848d0f5a08ea01cc011026e2cac591801f016200e20a2c1dd01d214e40e486dc8163006c5868e8b00e318e40384039961a00445918add13d2002c55985d9007202c454081dd020a43f465780a0826f004443380a4816318e40c485ed23b603bc05840a5a5f60c043dc88790186476a01cc00b0cf6108c0b780b123b612c41c4401f803e0eec01c8275029100e6008801f0b8a40a407588490072049c5778b0d05821ee45c1844a807309d400fc00b0022007c01c80a515662b745648b2b07860d3487e886b164627a455985d9026e0144540867b03ba035405040a590ce029209bc81d05f6037e82881c0814b00e41998011001600e400f8051084208749c487f10f72122c43c84c513a900e600f800b0022029406f8ab3041e049c3dc8038821b19ec341861b09861ce42a9823c80732c8c5778add03ba03fc093880f165627a487e810d16621aec0748039024b04f4105855a8073047c34183e713020ca43d980d50cd60dfc01c410d8fda1c1402089ad037e06ca074c669059d0396308861509d205cc28f40df90ce029600f800b00220144210821f25f60afc18085090f720f548ee40a18db23fc425c405180a2108c1a286231fda41440b2401f81be007c0a48867003f037c050801100163f843dc88790782374400f83f51baa0b6c17280a50be217a406581c1056e0f7c0a2814701ca1c345bc8829055a417497283511539037e05080110f7221e48ed83e5018603a45918aef161a006c6af8b310fda0b0c0df80df1d16414407285f081d3219c06140df8e1615043d140c387aa008405fc49102ea1fc2050c0110602049c43a887116a6219c00fc19f033217c482880208023004400cc9df229600ac497886b04a5004600886350032007c45a85b90df607bc3e88870803f007c01d827500760064008863500e20cca00fc019002218d4005801f15662cd405081a9046e47542468f188143028423040718312202c8ee401f8022006443383bb08c206240778b5307b900668e08071002200ec1998635003e09d400c40a5a0a246943d44071802218d400580711cd20f040528ab3166a0d3406585ed0be6123409240a5802218d4038821d0f7e39a4005801923b60eec0758469096e06fc3eb80e915662a7c3488d1c80e3004408f800b0d9a17640388ab315ba02942078ac906e20f0c64b834d030e40b487780de814b18d40fa91d516a60f041a680cb0bda17cc05f80eb20a2461a038c011003e0872028c3bb20a60d1200fc63503ea0e1c97d91d516a6476c43383d509c226ec07240198bd20d5425b872323b9004600f8631002222d42dc90ad0df6067484140118016014400f86310016)))) (q (q (q (ReplayFast.packedGroup 6 0x476a052c867083202761de800f08460f540b791db23a9024e5758afb164e12748a385dd164e2bac4f08bad16a223c47b785d4811b0ff4727817e808f1a4c1134011a4be2522007c419077a0d12005c28f07890016002800b008e003c25a87bf0dfe0d3c0538a870f4a1f5c1d38b8d15ad003e023800b000a0044007802b15a62b2c0498ad71abe11a404686ae8127002c007806d008e00143ff809303e22ad2023c00b001e01b4002809d008e12d41d394030f7e1bfc006834f0436324c5618ac5012344a45424047813a002c007806d000a024406080a501d207c437f8e0b0b8a2f2c3df802b15862adc05487d70f4a1e8c1c28215123619ec62581dd13aa011c53540e9805621ac3758ac2814b003c0f8800f013a024406080050f7e26f455b8071014a2aea060c00f279e0274033802a8123003c048802a814b001437e809d0016003c036801110f20f041a5834d0436032c396881d0ec2141c1908a8480e301c4015409d800a002c007806d0f7e024c406808d109a477c704807c81271efc0df80eb00e9023603680758dfe1efc43c83c123b612dc2f880cb09b100c624293aa801f003c357800f014a2b72007c005001e1f2403a8031096a356c3e5884906ed00c603a808d000a003c00580110062219c049403180ea0234002800f00160044018809395924bac649877304363aea018c00b002200c40468075000a003c3e48879012637444389357013a108410f83e910d21fc42dd86ff060621043b98a85081e2e4a04ec3bb08460d140cc891b0765024e5e5803910d22b0c55b8abb18b2411c3f185c280eb0234002800f0f9201d425a8d5b0ee2212414e407580ea0234007880f0062024c04e80a513d22bbc598820f03ba03fc35d80c101d2100c87440e9810a1e9c23e40c1819a03f409440a590ce01d204ec53710ce33dc577409380ea024600890aa811b02340059388811b002c2d6807580220eec0524031800a003c800821b00ea02340188c930629023600287c9147a477203ac005001e1f2451e800b1566477443380318eb61f2417e9001147a1bf41d383bb10f233cc172819909aa05743f684232592262c3ab400f802200141808f24800b0014007802b006201ce4358ac080d302a43ee8072806300143578005001600c4008800f00da00ac0348a2317aa43f485593cf005621ac5618ac50d7601d40398ab680eb171401590930c3e207c046842502561f1c03a93510c2a3a54003408d903e00ac84984250c3e1714386884f042a084467687aa80e716940ac84ed003d01a6002800b00620044007806d00562f2c9e790ab00ce21ac01585d9157604ec561867d0bae456c27a81648063002c007806d00622b540028ac107864f3c593801116361c1401585d91446476403485c51c16023405d881d1d0229e2034cb1b13b22c1433e83050cd24012018c00b000a003c5118705279e0044036802b00d21714705808d017603045e490ab103a1abc5e590fd00ce21ac55b8a6b02b216940ee93ad01fe00c2034c00b000a003c008806d005642ac03980690d5d01ce0058a230e0a1ffc9e7802b01d611a42eb84c3051a02746938c8d145a020c17690e11c3201cc974842480d31c143ff93cf005621ac55d813b0bae01a431c84c31a4632346c3408d970e1c143ff802b042a0acc87087ab00e6161c212406790d62b12032d3eb0122456a002c00501d607fc424800f00560044234806717aa019456a8b1b164a456c04685d680cb003c008800508d200ac03285d721550196005800501d60044007884900ca11a42e28067021a475c5ea81ff00da00ac04980e915ae053427b40e983fe42ac058915b0cfa51a426190ff02160a6c0748c86821b09c40b340e98c72013406a87ad137621e469d8ea323b50356222871320621612049cb1f15b22cb48ad808d8d760242033c7ff1be62e8c1fb860f0b0e31bc3ac4065800a03ac16080110b8a003c8eb8849005611a406a80930bae130c04e808d00ca2b2c0338ad680cb00ac8ad83270bae19f42ec806515d2044432c873a81270b0404987ff1be62e8c1fb907b1c6103560158b1f0bae130c952809d9a4e1ffc13482850e9d01c633e8064808f188c0c1861105d22d0200fc1090dbe1b74335801e8063027436e801f8652135a002c0050bea08c400f800f23ae002c008800500da00ac0188046803f003c8eb800b0022007c5ea800500da00ac0388acb15a62b6456b85a509da51a4018815914da4fac04e832907ce1a0c0e98c4a813b19ac2374071800a01c4018c6230bea3d9c0184071801e475c0058011003e2f54002806d005601c45728aeb14de2ba4a3481dd01d24fac09b86830cfe012c33583cf01aa19440c9407197aa00ac43e807121561694a34809d09da4fac0ac80b70212193c36f409d886629ec341867f03ba11346be93ad05ba19ac5204071963e027453e8b2d0d7603fc07491c3024a1a0c114810c808f2b9c58d8b270b4a2b544ec8233057209fc07f86830cd219ac025401f800a003c8eb8b870ffe0d0c5b984e917420e44142826b09ba1c643118a06800b007c00791d7001601b40158011000a02e40998acf160a2c24a348047160e273435d813700e229ca09bc13d03ba04dc36e8739102a064209ec6d90dae017c2d18108826f077429c86dd027a12242b782f4808f011c0a98b868267) (ReplayFast.packedGroup 6 0x39607287e5173e1a6c4bb86e481cb165c68e40e190ce2d7c4b78011000a319400784f50d9a03845569055029a304c8a340e19eba053434b8d1c8193009400289c915e2219c0088af920aa4d0c2e14025813a003c3ec807b019203840128b2481c31f7c3ec84f50d9a219c43f888100222c1c4ee8faf228e51a42fc896f03ca0cd424b8ce4819300140128af881672a2c5ba912a813b1b3400289e115f62c9c03d8aaf10ce07f203dc86700f30f84620807923aa1e4c0b788c880f30f8419d8c4123aa1f1c0b780eb1072397420d800680d7139c312811306be1db4356837b0576099c5d3834327160c2437383be80a7259c08640478e0a0512012c86700231c140a3809d083e106c6f28125000e0f940b782bf10721eac1ef8342801f001403c8025008e003c0358e690022103c1e087bf15fe0f848ed8ab319362a040298e070019014e31486ff25e212b43d1935f0caa26ec28f837b0b1e1862008c3f7081e001457f8e690f7e26b41f0837b1566326c540862901ca21343fc807b002243cc00382d900a602ca035c047004a1bfc3df8079166a2bbc246800d0e56086c035821b0dfe12343958add0ec22a6c1908c6105020a1c540824f09f618a412084eb00ef27ac8ba8948801f011c0128079166a2bbc0648e6901c22b2443586ff0f7e00141de800f083201dc21192f103320bca070cadd000a2bfc73483c113d21b34060935b07c219b45598c9b087610f418f839b123240b41b840c9804a1bfc3df8079166a1234006872b04360384035c297048625c45594047804a001403c8aff166a2bbc56e89e90d9a2c340238b311706353426681b120de01ac064813526b613f428081230b3639a42e083c102650326035800500f22bfc5868aef166a00940238b3113d2123c20786c9018101ae03c8b0d000a2cd45778025008e2cc437f87bf00d64bc4a2f87a280d701e4586800515fe2cd45778025008e2cc4266906f1a9a2e0c0d886ff0f7e2b744f4800d0e56086c14b824315663d746498e6915920f04060806b0875011e023840f161a001457f8aef008e0ad43df8add13d21b34060866d01924d6c7348c4107822acc64d803f0b8204ce22181e1036e244a064cb0d15de0ad439a87bf15ba1234006848504362a6c01f832105020a1c17b84fb0d722082023c00515ba011ca1587610191011e586800515fe2bbc56e89e9018219b4070935b1cd20f0421e843b007e011c2e040e18f7e2b74246848501932a6c81e8a4c80ef003c02bc3d527810096366807900ae2b240028b2b15fe2cd40128aee80d700fc2e0402590d6009202bc00500f203245958aff166a2bbc035815d0e6a1c1403b805702663d4c0028aff26b63e142fa8add13d205142008403156607cc64d80d3120224940878bad06e60804115826480af01dc035800501922cac57f8aef15ba27a4586935b056a015c200803f01c101de00280c916562bbc0ac807682bb2cac59a8aef166208ec39c873b0f621ebc5d684c7043608047c280cb004602645594159800a2bfc38281331ea6001457f935b1f0a17d456e89e91f4e0514559837103e6326c480810f175a0d2419c414587c20cec620818d028904ce20c814680ef01ac1ca800501922cac57f8aef15ba27a4586813526b6316459880571ea600fc3e085c10a1a10ec3d883d306922eb202bc09d00ad01ae00280c916562bfc5778add13d216dc035823b0f621ebc9ad8329036901ae57780050192001457f8b2b0b6e04cc03b8b311ca601aa03bcadd0fae001457f89e90e6a1c146f2814500ee2acc7a98f5d03e6393c4c387ea82672cac57f8b0d26b604cc598823b099a20446dc41338b6e1f5c39a805701271f043e940578e0a37944f486cd028e015c092841f08362acc1f2816f27c6001a03cc0791596024c56a86cd000a2b3456c8867004901de20c83bd001e108c1ea816f00ed01e62028078813b200c400809d0265054e1e485c10dca206a070c3c90dca143204ec41f000d01e603c809381d203f203cc0e1012621a44438ac110ce19ec0a380792689024e04980e1013a054c434888710ce094c33d8079877a003c21183d507be01e40b7817723b60d0c5a989b1037d054e366886712de00944e28ae1105a2d7c8a3814d8a1a17043d8826d104100964b7849d172a2e3c5d6935b0cee1ec401284ae813b05340029385110e219c33d809c829b001456f8af118b24e14443886715f219ec0a3c70502663794075413390062004003817506820f543c891dc81c304cc07041459ac6078c3fc932905822162099c0a501f9043637285a70b82208a070c0050126038408640fd90d2094a070c00501c204ac07e935c825704ec8f540fd8fc21f7c0958faa81c31f643eb80fd164a2c1438288671bca04941f28cf101c229e207ec13301fa04ec57040fd90ce1b3424e8c650bba25bc5d680fd171d04ee34c87f682671f843ef804f079204ac4e2914712de04a2095c3c918ca451c3728b8e82531b941588328824b2d4c1b3410d821a4e143ec8af90e0a1f5c6f28867083203aa086c7d915f21f5c5788867270a1c146f280eb083e106c678800714e20afc4d690e1125e03860f780e081d703ac1ea83df23b601dc00580ff82de1142049d35922a6024a07ed35b05a616d2075cba306d9024e002809301d3219c060c6ff0f7e113c43c847907aa)) (q (ReplayFast.packedGroup 6 0x1efc3d287a314224bc40064047808e003c180812710d24bec55a404f801e0c04830404780aa014c0078127000a01840278869011e0304560804713b2101468e80a50ce2035682685dc8183023c027805300c201540078301024e001483080c08193221c83191110812101c2ce8152818331f468e8f5711060296346868b0cf6219c1de80c120120292060c37101f6066c30d8f8708e1023e027805300c2023c02a40a58b8250f2047c00f024e021c94a8d1c810f003c180812720c2021c345859d20c5021e7ab8bf31a3a1a34546806f880a021a027c055001e049c3f087df0fae014c03087050602013c037840520c22aac8928ff316ee093c049875915ce130c2d284fd0a06263424c803280df003c093805306021f843ef840520c201bc3d887af1026110463e810880df10143f087df0fae1cd489b81a500de21fc888896f06de1c543898371049e3dbc1d680930212041c0258aa0809f015400781270fc21f7c02980610602013c582840528a2444c8a39061142e3fcc555404f97e6003c09387e10fbe014c04787b10f5e20444c6804f0147042429186de811f003c0938053226e1f843ef8405034a21fc88887150e260dc47b783ad002e041c1e4406180aa014c0078301024e001457b8061011b27242028d1d18721a348308aa31eae021e5bb804b0b8226aa030c00515ee0154002800f024e014c03087e10fbe1f5c4e48735080a021c56f89e7131a0f2406b8813034a01ba043c705001e049c00284e7012621a4646824f1572011c059406f8fc21f7c2d2925b131a0214495826522490186382806115e101ae08486dc80c31f5c3438869157237943f087df139210144339451024a013c1e4818102521b9403080d480ab014c0028afb164e003c093805510d22b149d38047155e27848a98c7f10ce221c07d8095077a19ec7cf8aea80ab0154002800f00a62bec3eb8b2713c21c1439a812722a601ac12782f90eb2024c2618aeb1b7216dc533859f02fe3b4434691110ba901ae8a9836e80ab1cd400780cf161217e42bd808c80a7003c8548126802f444418b8671200900463379006801f470400b806f0022003c207805300aa03f45988b931535015602a8017001e004403786ff0f7e1894002877906d621e475d872b078237441b0821b095233cc0ce806b26de0d2c7d8406b809a1f9a02ac00f002201bc00b805302361de407e920e80a71bfc3df86251fd21d7c27380a310023aec15d805509661094a1d40178022003c3df806b1882014c9898179011e030473486ff23b60f942598087002e43ca047c6ff0f7e1de4412406f8022003c037808f15ba02743af8779241d0276564811b1d763334559408f81fa01be00887bf0e1e003c27a86cd000a0304620806b011e2cc456e8aff166a2c345598f5d07fa1aec5da83c912ce25fc02987d70a1a01bc3da85a726e9014e37f87bf0f4a014c053408f81d20042035c0110f7e003c5a6805389660962008c05315ba004443480a5156901561de84190c21014e02a806b1592003c0088625198e2f8c07d824f00a6023c5988739098618644358418811f35a4049880306f5014e0078011000a01540358ac917c6093c663840f16562bfc4f4808f09ea1b343eb8e4f01262cc413087db10d60ef420c842302aa36a416387130e2a014c0ab8339020e0f1c10c405387ce014c48f8f5f1d91024e2738e6e80d703f402ac055165601ac5988011000a2bfc4f4800f011e189427a86cd27d6024c3bf8739171a016c2618a9b013a2acc7ae80c900a6100c1b88121020e32fc28e40c98e72342447c84d10f5a1ebc0118a0a813b001419d83e110ee02641b1837d01ee303441c842d038a4752049c0551656003c002808f00d62cc49f58aff13d213d436687db0126014c201815706720dbc1b88441059a09840838813075a1c4a049c00515fe06047ae809280d70154595800515fe003c008808f09ce1c14023806b15662a6c115912b049e1d643eb811719de28841658a80811f2cd407e8055814a0042012c441236e10f2008c011004a00145958b35161a2bfc3668055088a272c3d887af15922b744f4840f228e33240858329066a245447d886b205a16d464b80dd0bbd01560128b2b002201540028b35161a2bfc00784f50d9a2b744f4840f228e0ff40a687af0a1901560028b35161a2bfc6cb805480a70f2403d806100a5015656e89e9081e451c1fe8e4f04e601ea008c005001e009456e8b351656023c5868aff13d213d4366801116621dfc39c934327d634245df865900b625bc1fe831d0c86156402a4011872a001459a8aff15ba27a400784f50d9a00443e08f53013a05343478445139617e43d686e5021615d42678c4112121044559815f044a26dc9638652813b00440028aff030219bc5a985df1882036c559408f961a2bfc27a8d9713d21b340478b310fba25bc1fe83c900a606042ac809396a63104559408f8e6a024c0084025804a03f203dc3e707920ca43728cb880f3101c18c902b17ae01741e94025872a1b34002802513822b3456c8ad510ce01e454f946903ee15644b782250b6a023a012c09d004a032403d80e113b22c14555886716be0044592855920aa1434072c06f0b960f3472840e180f60324012809d0d9a03844e68aa510ce3d740088b070e7203942bc8d1c81cb0394204853f110d) (ReplayFast.packedGroup 6 0x2b4c00193cf00562b6479080cb008e017c04c8b95159604bc1068acf009e047c36c945115ae061c9f584bc802f003c00580030056011c5ca83e1067601f440680170636095c01290bd1132001c1fb85dd004e125c2ef80cb0132086c855842b067615b418d82571f4e00bc38a82d70f5a1cf41ba812d1b3900be19d831b04ae2ba427187150f5a04b46b181d901ea29ec2c981dd1811005e0078003279e00ac0238b9506760f841a380570bbe032c04c8365043600bc2ee84970bbe2fcc7a98b950e2a005c02e8b0900be1ec406882470e71017633e8d3f0bae36bc0588bbf1f9206bc06e873b11fa204403c4017972a2cb4583805f0f6219f42eb81eb002d00be00183e1067601f440693cf00561c140278ae1005e0c4202bc00b0172000a027c3e100060cec03e802b000a1c145c3808b01e6109c1244047801e000c005802b008b199c855400f87c2000c19d807d00160014566800f008a002c0028af500064f3c57d802b001e017c56689c907c20cec03e880d068e0c6c12b889907ee009457c93eb04e604f438886830792247402387af0dca007c40b8bd6808f12ac0d2822e804b0f8419d807d101a0c6c12b90bd000e2e1c0128b53025901169e78afb15ea27240158af10cfa514468885d722b64c24261810b008a2be40888244808b00ac5c384ef0116349c213826e801f00140058af5001e31043d683e123aa4184005800515ea000c01586690cd64f3c5668afb13920cec03e880d068e095c85e8899000e0fdc2b681a5004a2be425593eb04e61c441c9402586760f845c3838d0ff2081c0cb8450801f31043d683e123aa0014001802b15e219f45c88a7101da026410d84aa80170cbc001c04f008a1bfc0018047001e00140128aff16462acc33385dd091a0034808821b0ee21dcc1a580530782002a027c04f000501160018047001e0014022804f90d6013a022c80f10ce27a456e8aff16462cac5598f210cce036c06980890bba16041e6849f0089013e00183152336011a012c8670005002e4148bc28007011c001800b009e00946f880470006002c027800f004a41743b9886901390096007840f008e203c0028ac9137a2ad455c8abf153a3fcc7ae912506e2021c127805715862e4c35d8261150a00943b9888728561f8c27a808d09fe07244c640578fda0942027c6ff0f72418408d80571d4d002e02387b90016465c02340418afa08f2005c3d5018626ec1474003808e203c0078005000627a456e8aff16462cac0058b310082103c56482730496283c130805d009e0f0c4b7808917021754389404f9dde013a02ec1db078e10f2027c393008b175438a404193d20e548cd8ab32012470c474896f06b9002e023800f0082023c04f92ea8007011c407800f000a01740228003081e4e143578c7d215221a45608a9d1586021c1b78371172609cc77790090d76098401285d5006a221c389851d0bb61f8c08384c080070014007805d18fa011c407839500062b345698ad5153e470c0fb896f201208942ea80350e26121c5c04003880a003c46180470f7202fc022805d101e013c00180470f7202fc407808717260dc435d8025110e1f5c24581bf06860a3c00580c323b60ee441c8db4804b1a2c346839d010a241c49e802503ba1b4481f85de800731f45928aad1dde021c1b7837120123fcc19485d5160e240c49389891a420ef403080a1110e0cfc03f800304c9028633d8422809f003c46180470f7202fc022800500ba31f44078af715f22a8c1b88b9304e61aec5bb804f01420cc444381d503ba17e43eb87e308da122c0df80ac809f19ec34586870d1a013c1ce8af10a9a23c41678907077a476c087833d08a20f7c0564045800a003c02e8047013e4e142078c7d101e42a44348ac1153a021c04a8abb008a2ada04fc0470f721fb438287a307aa122c05f89ad037e0d0c8ed83b9182e002a02ec04723363fd4023919b081e0014007880f011e4e141a390a910d22b044de8ac317260dbc131896f04e6013c44391110fc6042402e404f8d161a34027408f808e1ee43f6870500ae4482046c6710281021e343813b110e17e46cb8e4f066205fa001c003021d01e64b585a880df087c08a861a80c303647c285aa80bb0f4c1ae9240809f0214084893d0049011e00783011e4a011c0078301024e001402789c1159a2b4c56c8ad51ee62b5c8308a9f186651a402a8869110e07dc17b90090c5e08ac49b83231042104c2444055a8d230cc345868d10d207dc804822500f600d417892ce809f011c0078301024e00140278bd52152018402a808d00de2c94555900900ba221c83187e50812021c2ce83e7091217041db8dbc80bb4024345868d11063fcc03c8319229201742e5407987ce01e429180d4810f19c42d1914080f3285c2e09375079a04e2037c005001e049c023804f21520c040308055011a2f547ab80870bea03247ab8bd50d161a34037868d0d163d5c4348bd5155a1cec61a805b00f201ec1f383a50146256c2d2852b26b502360468af680ab42a45ea8afb164e2cb455780550bea347439c868b12de025404f91c3065217544aa806b8a561c4a02acafb019e2c243f2905500a901860078127008e0c0403087d910d24bec5614061801e049c180886925f62b1202ac0cf16122e0c8888eef238607240354047801e0c04792804680a7))) (q (q (ReplayFast.packedGroup 6 0x4760802d10f100864338015003f00e4279401984260cf200bc3bd0002031405d84230042068410f87990f22115489c401580020f6c00a91d501fe0a3a00ac00107b621e48ea843f07be105c3cc834301ce118a007c21d00020f6c43383bb097e11648ea400b877617a406f85ec800b00041f58d188007270c000c0050002500c0014005800a002c001806d00321b34015800f159a063c2ee848d15b2017c4f68b85002e2b5c00087bf001a086c1a5802f003e0052011c41d004d007e01586ff09020e541e090091e46270400f8acf004e04b426e8941076a0f4456582d5059a335a00fc5d709a618dc170824c801f002c001806d003200ac00786670bba12342158f23201231f4000870f10fa003410d834b079a007c011866700be0f3479080d308561aec24484ff1b5e1b7c684843508d9008e333805f0bba3c840698f2300661f4c013904d0651007e001800b00da0064000802b001e199c2ee848d002e31f4006821b06960f341e08c930f7e1bfc79080d30856402443e8b2d158a1aec240801f1a1219142b6813f000e008c03e84730685007e020808d0db21b5c2b98108801f000400280030056002c0368017003231f457c86ff0f7e2bec4358ab9003e0d2c10d800d1d7600943eb87a3047e2d04978856106861de48ed83b907ee003a012c73b01524da43bc8ade803f40f40004019800600ac00c90aa802f00040019403000a000c0158019002e007c0c78024805f1a0c0ab86d8804f240c1f3810f2135007e001802b002e007c33380258bba123400086fd0016000c3df87ff0062003200fc0030056002c0368019002e2fcc00880010e6a1c3c43e8b1f003e2c0c87f80e5088a1f4c2864017802e007e00086fd0016000c00287bf0ffe05ec7f492f1090a014a00bc003000a2bec566801915ea272400086fd00562bc433e80710bf22b7c261875f205d00060058019000600149e7806d005631f401280010022005c56a8b1b164e2c943338f210856017c35d8b850bba0e741f3890f10d6061400f8a1709fe04f47bd866d04c219f412a873c803f0f341a582212816107423b8652802f00040088f53002e2b4c0c78f210bba1b8c2df845303f1005e7a98011215643f43338f210856018c5c285dd006a16fc4c284970e2a1ecc02f85ef1482100412e836e80032bd45668af715f22bec87e806900021aec0ed866b01622ddc1e786df0886017c2018815102e0f5c39c871312ae14aa000c6bb21fa000402f813d0d06005c1e4848902021b7c4118279086e10e47d3834c800343f403486bb11e2193c18b813712a60004013802f0102327c00f8815102e01ac39c402f8652122419b88210dba10dc21c8304804f01942eb402598fa01b40158025002221ac8558667170a17740138ad50b0207da013c02b2156199c2ee886b00da00443ff873518fa4f3c2158027164e2b0402f8033160a21f439a87d3209a00bc2e0804b036a10d41db834a8067199c02f85dd0cfa175c89190c9011a0462013d0ab0856199c2ee8b851e4200443828c7d1ea6125c2c090fd062e018c01189851ea6199c38a87ad0f661e9402f82af0792097410240258e0a1ffc9e78c7d00562bd45668af715f621ac55c802715e22dcc012802f07ee386485184dd179a0e7c5d084e90a1d00be3ff8b730e0a0dbc0a1824f133a0e441cf4027a79e2bec38287ff005619f42eb84c31a4e1d3c12780b306de1db42008adf099202da012c08b0126093c05940198032000a00bc67f09ad003e9658af88017000c005802b000a4f3c3df86ff001e005c013802500ae199c2ee848d001a086c121839910d62ad40488ac2804f000c0158017000a002c3df800f0d624f3c3878027023642ac3338f210bba12343e7800d0a5e090c14b933f09ea175c8ad8daf0cfa31cc23a81a7015e1f543298187094621ac0af891112a1009e3e1800a802f0014001800b0f7e003c35893cf0dfe00ac4e48af5159a2bec57c8017004a046c55c936717c64b2c1218779001a279c56f848d09fa1cdc054402587c204b46b14017800a000c00587bf001e2be43588acd15ea27240158af10bae2ed426985b10f862ae2007c6ff0ffe05ec1ad87a50106349c7b1848325e201dc83d400b800600ac0078073001e002c0018347005600140128017002a000c01593cf2156177424b842b0bbe2fcc7a98b9510fa00bc2fa803300ce017c17193eb01a20f9c1ce8739004e21ac485895f0fae0fdc0c288990cf60ec2019c003005610ac7a98b95279e1ffc022805f0e0a1ffc015886b156e4984049876d049e020c542836f21c233f41508401030200ca022cac515d62f8c1278092805f10ac5f9802f00ce21ac55d867d22b6042c1118244805f177424b85df172a019c02f8be11a7e175c8ad80b10216056a012c00f0016000c0158005008a005e0ca802a801f002c00193cf068e00ac00283e1067601f4406800f13b22b5458d8b2715ee199c79085dd0856017c00b85f50636095c0128899164a0fdc7d3802708ea09546be81bd08f9009e7d387390e7a06f416b81dd038e124c2e08440802f199c2ee8ad51e42062c58284f50cfa34fc05890c9011a1192007c00307c20cec03e880d001600ac0078047172a005c5698acb1e42032c04c821b004e0c6c12b90bd1132001c1fb871509c61eb40968d350c35009e007800b002e) (ReplayFast.packedGroup 5 0x2cac0018a81001e005456483cb04ee2c8c4f4800108623c341dd800b002e2c34a188105081a102c1b9801f004e2cc400482830dc9009e000873500921a245bf8cbf211d007e0669097072e02d200bc001212600245bf8cbe80170eec00a8001003a002c3828049056e2dfc028887923aa087c302884f1446005c4018a2c801f0014001800902921eb465b8000801b169465088231c9e3f1c2f5400580020034433801526b2003c4338015004e0014001801f20ba4b048408a9d005200b6734800107822dfc1a584b3012d00a600a86ff023e00042188053156e50ac17582971576200c3a28169077a01ba00fc6ff00020e0c01481e90ef2007a014c0150f7e21c437f942b1f564204010c5a500520084734402980860a7c04d8504804f219c0078025800200647348b7f096e0f5413e402180022dfc1f6845d094a0f544c5943b054500160008005001b0fac734800e800b0014006800320ba003c4338e69002a0f049b7400d801e05b4007800300021efc37f800d0042007425a80a70f4a3abc43383bb08b5008600780010206000c3af82b710ce005402c817c801b003c00080270b8a003c00088671cd201245bf4005801e003400289eb00020fac93c801916aa4622006c003001a008200fc0e31cd1006637f87bf00020d3c26f801c801b003c012801f001a086c4b8800e801b003c01486ff0f7e000c0068ebb0ef20a9497886550f4616442c788670c320ef400c40298002009e822801c804b1d8475d821b12e2007e4348867002a2a72009cb7f23a9003e0169359001e00b49ae400f805a003c00083eb002600f41bc802500020de41f5853b01e206ac1ff801d003e27ac74e8609050a42cc3e387a917fa41ea012c86915722adc5d687471f09007e00080290039003e001802d17a60004218800f20ba00c2007c003005a004c08f8bd32152003c0008431070621a454e8ab9012a07dc4b79009156e0894116804d006a121c7608b810e261eb443c802507de117c3b68467006604ac19f81d0802700b49ac8027000600b401c801f10d22a14433801301563ed2009c3bd0e0a213c4f58bfd07be13a414283af0a32004a01cc0010862417456089bd00632a746c381f6804f00b49ac8003005a00e40078031004e4204345868d270a21a45ea8ac114d62b0c3ec93eb0e76016c0e3807a807300b49ac802d0006003c840803100020fac9c2834704ee21a40468ac114d64b5c0138fb50fb2342439d805b10f20e4c6474033800210c45608ac5153a2b0c3ec8054806300b4007800318fa0004218908110d22b0454e8ab914d64dbc0fb8c8905a2121a016c8670029009e0148000804b)) (q (ReplayFast.packedGroup 4 0x1cac598877915de16942478d5f0dbe008c12f84bc8017001c0028ab300062c8c540904915fe009400c8d3f25d611a403a4007800a2cac559800313d200042188007153641740e7400780060014595800b001a2bfc007811f166a2acc59189e9000210c41c1801515923d7c04a8aef009a004c586854f018e3bbc598876d06b2005c00d87ad0f621b94223874d246a001c6ef80cb03ce0f2471280fb2135006e22287d31035005e13b83131c722dbc16285ea80272b247af8b3516562c8c4f483bd0c5a03e4598800923864fac3d79235019601341c1811f0862053c05e80fb1aca0dc4211840d0cf60742006c00f000a2cd4559800316460004098801507764bac13b8383001a04740c48012801b0eec4f4800108622bbc00e85a500922dfc43c91d50f5a06040f680ef0342003493f849b136a052a007c003000a2acc0078a9b045641744f48001086207da007c0051566000c59189e9000210c40078aff00223c8433380d30bba160443581f6801f00041c1811f000a000c5918b3508623c340988b0d22b603ec007811d0c7201340a8845f23a9003e5869451003627a4577803f0b4a357c7ff8c4b1e6a1f4c9ba874c80170014001800f00160054975400b800600145408b3516562acc4f4800b15fe002406c86e90c0d002e0028ab3166a) (q (ReplayFast.packedGroup 2 0x2002c00500024f2c0034005800a000400383eb000621e43d68008800f001c00280030f7e002c19292ea8017002c08f80070dfe1efc0028ab300062c8c000843100320e0c57f800d005a1efc43880150006001400c86ff16462cd457780212855003659a89e900223c8433385dd01a6017c017848d090a) (ReplayFast.packedGroup 1 0x5800500120004003803b0056000c0d6846a800f001400340098012002e6b58000801300140008037000a00ec003c867002a0cca002c00505de))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2161839 : (runProg 6 (evenMask 217) (s2161839,get4 s2161839 0) p2161839).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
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
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2292 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h28 h44 h52 h53 h58 h59 h61 h64 h91 h110 h117 h122 h123 h125 h126 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u62 := (R u126 Z3158 126)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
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
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2161839 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u117 Z2844 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z795 1),Z3953,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u27 Z1539 27),Z2197⟩,⟨⟨(R u7 Z296 7),(R u61 Z3226 61),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R (R (R Z973 u28 28) u52 52) u148 148),Z4031,(R (R (R Z973 u28 28) u52 52) u148 148),(R (R (R Z973 u28 28) u52 52) u148 148)⟩,(R u65 Z1676 65),Z2385⟩,⟨⟨(R u27 Z480 27),Z3422,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u71 Z1144 71),Z4123,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R (R (R Z1823 u44 44) u52 52) u164 164),(R u121 Z2522 121)⟩,⟨⟨Z633,Z3811,Z633,Z633⟩,Z1417,(R u71 Z1991 71),Z2693⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z850,Z3972,Z850,Z850⟩,Z1575,Z2252⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u126 Z3294 126),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z995,Z4051,Z995,Z995⟩,Z1715,Z2409⟩,⟨⟨Z528,Z3491,Z528,Z528⟩,⟨Z1181,Z4144,Z1181,Z1181⟩,Z1844,Z2573⟩,⟨⟨(R Z682 u110 110),Z3895,(R Z682 u110 110),(R Z682 u110 110)⟩,(R (R Z1449 u25 25) u157 157),Z2023,(R u117 Z2745 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2908,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z884,Z3992,Z884,Z884⟩,(R (R (R Z1612 u28 28) u64 64) u160 160),Z2268⟩,⟨⟨(R u65 Z408 65),Z3315,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u117 Z1048 117),Z4083,(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1745,Z2429⟩,⟨⟨Z566,Z3599,Z566,Z566⟩,(R u121 Z1260 121),(R u117 Z1884 117),Z2621⟩,⟨⟨(R u71 Z726 71),Z3913,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1481,Z2062,(R u117 Z2785 117)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z3102 u122 122) u123 123),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u27 Z913 27),Z4010,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1631,(R (R Z2326 u110 110) u125 125)⟩,⟨⟨Z448,Z3373,Z448,Z448⟩,⟨(R u70 Z1097 70),Z4103,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1775,Z2467⟩,⟨⟨(R Z602 u5 5),Z3665,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1312,(R u70 Z1938 70),Z2677⟩,⟨⟨Z761,Z3931,Z761,Z761⟩,(R u126 Z1514 126),(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z2815⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2849,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z824 65),Z3957,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1544,Z2205⟩,⟨⟨(R u71 Z302 71),Z3245,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z978,Z4036,Z978,Z978⟩,(R u65 Z1684 65),Z2389⟩,⟨⟨Z487,Z3441,Z487,Z487⟩,⟨(R u71 Z1152 71),Z4128,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1828,(R u121 Z2529 121)⟩,⟨⟨(R u6 Z647 6),Z3820,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1421,(R u71 Z1999 71),Z2697⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2890,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z858,Z3978,Z858,Z858⟩,(R Z1583 u91 91),Z2256⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3298,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1001,Z4055,Z1001,Z1001⟩,Z1722,Z2413⟩,⟨⟨(R (R (R Z550 u28 28) u44 44) u140 140),Z3501,(R (R (R Z550 u28 28) u44 44) u140 140),(R (R (R Z550 u28 28) u44 44) u140 140)⟩,⟨Z1190,Z4150,Z1190,Z1190⟩,Z1849,Z2586⟩,⟨⟨(R u7 Z694 7),Z3899,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1459,Z2034,(R (R u117 Z2751 117) u125 125)⟩⟩,⟨⟨⟨Z163,(R u121 Z2942 121),Z163,Z163⟩,⟨Z894,Z3996,Z894,Z894⟩,Z1616,Z2274⟩,⟨⟨Z417,Z3320,Z417,Z417⟩,⟨(R u6 Z1063 6),Z4089,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1751,Z2433⟩,⟨⟨Z573,Z3613,Z573,Z573⟩,Z1286,(R u117 Z1895 117),Z2630⟩,⟨⟨(R u71 Z732 71),Z3917,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1486,(R u121 Z2098 121),(R u126 Z2790 126)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u61 (R u57 Z3118 57) 61),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z928,Z4016,Z928,Z928⟩,Z1635,Z2331⟩,⟨⟨Z454,Z3380,Z454,Z454⟩,⟨(R u70 Z1103 70),Z4107,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1786,Z2471⟩,⟨⟨Z610,Z3690,Z610,Z610⟩,(R Z1320 u122 122),(R u70 Z1950 70),Z2681⟩,⟨⟨Z772,Z3937,Z772,Z772⟩,Z1519,(R (R Z2164 u110 110) u122 122),(R Z2830 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2862,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z832 65),Z3962,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u27 Z1552 27),(R Z2217 u123 123)⟩,⟨⟨(R u71 Z310 71),(R (R Z3258 u123 123) u125 125),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z984,Z4040,Z984,Z984⟩,Z1696,Z2394⟩,⟨⟨Z501,Z3449,Z501,Z501⟩,⟨Z1158,Z4133,Z1158,Z1158⟩,Z1833,Z2560⟩,⟨⟨(R u6 Z653 6),Z3854,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1425 u91 91),(R u71 Z2004 71),(R u117 Z2729 117)⟩⟩,⟨⟨⟨Z88,Z2897,Z88,Z88⟩,⟨Z868,Z3982,Z868,Z868⟩,Z1587,Z2260⟩,⟨⟨(R u1 Z373 1),(R u126 Z3302 126),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4060,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1730,Z2418⟩,⟨⟨Z554,Z3521,Z554,Z554⟩,⟨Z1202,Z4157,Z1202,Z1202⟩,(R Z1874 u5 5),(R Z2592 u122 122)⟩,⟨⟨(R u7 Z704 7),Z3903,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1466,Z2045,Z2766⟩⟩,⟨⟨⟨Z189,Z3052,Z189,Z189⟩,⟨Z899,Z4000,Z899,Z899⟩,Z1621,(R u61 Z2292 61)⟩,⟨⟨Z428,Z3328,Z428,Z428⟩,⟨(R u6 Z1074 6),Z4093,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1758,Z2439⟩,⟨⟨Z578,Z3641,Z578,Z578⟩,(R (R (R Z1295 u28 28) u58 58) u154 154),(R u6 Z1918 6),(R Z2642 u123 123)⟩,⟨⟨Z745,Z3921,Z745,Z745⟩,(R Z1505 u62 62),(R u121 Z2106 121),(R u126 Z2794 126)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u126 (R (R (R Z3205 u110 110) u122 122) u125 125) 126),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z948 u91 91),Z4021,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1639,Z2340⟩,⟨⟨Z463,Z3386,Z463,Z463⟩,⟨(R u7 Z1116 7),Z4113,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1796,(R Z2482 u110 110)⟩,⟨⟨Z618,Z3745,Z618,Z618⟩,(R (R (R (R u27 (R Z1345 u25 25) 27) u28 28) u59 59) u155 155),(R u7 Z1967 7),Z2685⟩,⟨⟨Z781,Z3942,Z781,Z781⟩,(R u126 Z1525 126),(R (R Z2168 u110 110) u122 122),(R u117 Z2835 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z840,Z3966,Z840,Z840⟩,Z1563,(R Z2221 u123 123)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R Z3263 u123 123) u125 125),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z990,Z4045,Z990,Z990⟩,Z1704,Z2401⟩,⟨⟨(R Z521 u91 91),Z3472,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1172,Z4139,Z1172,Z1172⟩,Z1839,(R (R (R Z2566 u49 49) u58 58) u178 178)⟩,⟨⟨(R u70 Z667 70),Z3868,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u61 Z1432 61),Z2016,(R u117 Z2736 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2902,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z876,Z3988,Z876,Z876⟩,Z1601,Z2264⟩,⟨⟨(R u65 Z399 65),(R u126 Z3306 126),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u117 Z1039 117),Z4079,(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1741,Z2422⟩,⟨⟨Z560,Z3547,Z560,Z560⟩,Z1213,Z1879,(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨(R u71 Z717 71),Z3907,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1477 u125 125),Z2054,(R u126 (R u117 Z2781 117) 126)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3098,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z905,Z4004,Z905,Z905⟩,Z1626,Z2317⟩,⟨⟨Z437,Z3355,Z437,Z437⟩,⟨(R u70 Z1089 70),Z4098,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1769,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z586,Z3647,Z586,Z586⟩,Z1300,(R u6 Z1924 6),(R Z2646 u123 123)⟩,⟨⟨Z752,Z3925,Z752,Z752⟩,Z1510,Z2117,Z2811⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u126 (R (R (R Z3209 u110 110) u122 122) u125 125) 126),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z952,Z4025,Z952,Z952⟩,(R (R (R Z1661 u41 41) u49 49) u161 161),(R Z2354 u62 62)⟩,⟨⟨Z472,Z3413,Z472,Z472⟩,⟨(R u7 Z1129 7),Z4117,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1806,Z2486⟩,⟨⟨(R Z627 u69 69),Z3752,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1413,(R u7 Z1976 7),Z2689⟩,⟨⟨Z789,Z3947,Z789,Z789⟩,(R u27 Z1535 27),(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z2839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u117 Z2845 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z798 1),Z3954,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u27 Z1540 27),Z2198⟩,⟨⟨(R u7 Z297 7),(R u61 Z3227 61),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R (R (R Z975 u28 28) u52 52) u148 148),Z4032,(R (R (R Z975 u28 28) u52 52) u148 148),(R (R (R Z975 u28 28) u52 52) u148 148)⟩,(R u65 Z1679 65),Z2386⟩,⟨⟨Z481,Z3424,Z481,Z481⟩,⟨(R u71 Z1146 71),Z4124,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R (R (R Z1824 u44 44) u52 52) u164 164),(R u121 Z2523 121)⟩,⟨⟨(R u6 Z635 6),Z3816,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1418,(R u71 Z1993 71),Z2694⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z852,Z3973,Z852,Z852⟩,Z1576,Z2253⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3295,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z998,Z4052,Z998,Z998⟩,Z1716,Z2410⟩,⟨⟨Z529,Z3495,Z529,Z529⟩,⟨Z1184,Z4146,Z1184,Z1184⟩,Z1846,Z2579⟩,⟨⟨Z686,Z3896,Z686,Z686⟩,Z1455,Z2025,(R (R u117 Z2747 117) u125 125)⟩⟩,⟨⟨⟨Z141,Z2909,Z141,Z141⟩,⟨Z886,Z3993,Z886,Z886⟩,(R (R (R Z1613 u28 28) u64 64) u160 160),Z2269⟩,⟨⟨(R u65 Z409 65),Z3317,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R Z1051 u69 69),Z4084,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1746,Z2430⟩,⟨⟨Z567,Z3602,Z567,Z567⟩,(R u121 Z1261 121),(R u117 Z1886 117),Z2623⟩,⟨⟨(R u71 Z727 71),Z3914,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1482,Z2063,(R u117 Z2786 117)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3103 u123 123),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u27 Z916 27),Z4013,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1632,(R (R Z2327 u110 110) u125 125)⟩,⟨⟨Z450,Z3375,Z450,Z450⟩,⟨(R u70 Z1099 70),Z4104,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1777,Z2468⟩,⟨⟨(R Z604 u5 5),Z3668,(R Z604 u5 5),(R Z604 u5 5)⟩,(R Z1317 u122 122),(R u70 Z1941 70),Z2678⟩,⟨⟨Z768,Z3932,Z768,Z768⟩,(R u126 Z1516 126),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2850,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z826 65),Z3958,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u27 Z1545 27),Z2207⟩,⟨⟨(R u71 Z303 71),Z3246,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z979,Z4037,Z979,Z979⟩,Z1687,Z2390⟩,⟨⟨(R u27 Z490 27),Z3443,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u71 Z1153 71),Z4129,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1829,(R u121 (R u117 Z2531 117) 121)⟩,⟨⟨(R u6 Z648 6),Z3823,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1422 u91 91),(R u71 Z2000 71),Z2698⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2891,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z860,Z3979,Z860,Z860⟩,Z1584,Z2257⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3299,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1002,Z4056,Z1002,Z1002⟩,Z1724,Z2414⟩,⟨⟨(R (R (R Z551 u28 28) u44 44) u140 140),Z3505,(R (R (R Z551 u28 28) u44 44) u140 140),(R (R (R Z551 u28 28) u44 44) u140 140)⟩,⟨Z1194,Z4152,Z1194,Z1194⟩,Z1850,(R Z2588 u122 122)⟩,⟨⟨(R u7 Z695 7),Z3900,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1460,Z2035,(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨⟨Z164,(R u121 Z2943 121),Z164,Z164⟩,⟨Z896,Z3997,Z896,Z896⟩,Z1617,Z2275⟩,⟨⟨Z421,Z3321,Z421,Z421⟩,⟨(R u6 Z1069 6),Z4090,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1752,Z2434⟩,⟨⟨Z574,Z3632,Z574,Z574⟩,(R (R (R (R Z1291 u25 25) u28 28) u58 58) u154 154),(R Z1900 u69 69),Z2636⟩,⟨⟨Z735,Z3918,Z735,Z735⟩,Z1487,(R u121 Z2100 121),Z2791⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u61 (R u57 Z3124 57) 61),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z931,Z4018,Z931,Z931⟩,Z1636,Z2333⟩,⟨⟨Z457,Z3382,Z457,Z457⟩,⟨Z1105,Z4109,Z1105,Z1105⟩,Z1789,Z2478⟩,⟨⟨Z612,Z3692,Z612,Z612⟩,(R Z1321 u122 122),(R Z1952 u110 110),Z2682⟩,⟨⟨Z775,Z3938,Z775,Z775⟩,(R u126 Z1520 126),(R Z2165 u110 110),(R Z2832 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2863,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z834 65),Z3963,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u27 Z1553 27),Z2218⟩,⟨⟨(R u71 Z311 71),(R (R Z3259 u123 123) u125 125),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z985,Z4041,Z985,Z985⟩,Z1698,Z2395⟩,⟨⟨Z504,Z3469,Z504,Z504⟩,⟨Z1163,Z4134,Z1163,Z1163⟩,Z1834,(R (R (R (R Z2562 u49 49) u52 52) u58 58) u178 178)⟩,⟨⟨(R Z656 u142 142),Z3865,(R Z656 u142 142),(R Z656 u142 142)⟩,(R Z1426 u91 91),Z2005,(R u117 Z2730 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2898,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z872,Z3983,Z872,Z872⟩,Z1589,Z2261⟩,⟨⟨(R u1 Z379 1),(R u126 Z3303 126),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4062,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1731,Z2419⟩,⟨⟨Z556,Z3524,Z556,Z556⟩,⟨Z1207,Z4162,Z1207,Z1207⟩,(R (R Z1875 u5 5) u53 53),(R Z2593 u122 122)⟩,⟨⟨(R u7 Z706 7),Z3904,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1468,Z2048,(R (R Z2777 u53 53) u62 62)⟩⟩,⟨⟨⟨Z190,Z3095,Z190,Z190⟩,⟨(R u27 Z900 27),Z4001,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1622,(R (R Z2298 u41 41) u173 173)⟩,⟨⟨Z431,Z3351,Z431,Z431⟩,⟨(R u6 Z1076 6),Z4094,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1760,Z2444⟩,⟨⟨Z579,Z3642,Z579,Z579⟩,Z1296,(R u6 Z1920 6),Z2643⟩,⟨⟨Z746,Z3922,Z746,Z746⟩,(R Z1506 u62 62),(R u121 Z2107 121),(R u126 Z2796 126)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u126 (R (R Z3206 u122 122) u125 125) 126),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z949 u91 91),Z4022,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1640,Z2342⟩,⟨⟨Z466,Z3388,Z466,Z466⟩,⟨(R u7 Z1118 7),Z4114,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1798,(R Z2483 u110 110)⟩,⟨⟨Z619,Z3746,Z619,Z619⟩,(R (R (R (R u27 (R Z1346 u25 25) 27) u28 28) u59 59) u155 155),(R u7 Z1968 7),Z2686⟩,⟨⟨Z784,Z3944,Z784,Z784⟩,(R u126 Z1526 126),(R (R Z2169 u110 110) u122 122),(R u117 Z2836 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z845,Z3967,Z845,Z845⟩,Z1564,(R Z2222 u123 123)⟩,⟨⟨Z315,(R u126 Z3291 126),Z315,Z315⟩,⟨Z991,Z4047,Z991,Z991⟩,Z1705,Z2404⟩,⟨⟨(R Z525 u91 91),Z3473,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨Z1174,Z4140,Z1174,Z1174⟩,Z1840,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R u70 Z670 70),Z3870,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u61 Z1437 61),Z2017,(R u117 Z2738 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2903,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z878,Z3989,Z878,Z878⟩,(R (R (R Z1609 u28 28) u64 64) u160 160),Z2265⟩,⟨⟨(R u65 Z402 65),Z3307,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1041,Z4080,Z1041,Z1041⟩,Z1742,Z2424⟩,⟨⟨Z561,Z3548,Z561,Z561⟩,(R u121 Z1249 121),Z1880,(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨(R u71 Z720 71),Z3908,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1478 u125 125),Z2059,(R u117 Z2782 117)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R Z3099 u122 122) u123 123),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u27 Z907 27),Z4007,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1627,Z2320⟩,⟨⟨Z440,Z3357,Z440,Z440⟩,⟨(R u70 Z1091 70),Z4099,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1772,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z587,Z3651,Z587,Z587⟩,Z1301,(R u6 Z1925 6),Z2674⟩,⟨⟨Z755,Z3926,Z755,Z755⟩,(R u126 Z1511 126),Z2135,Z2812⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z954,Z4026,Z954,Z954⟩,(R u65 Z1670 65),Z2382⟩,⟨⟨Z474,Z3415,Z474,Z474⟩,⟨(R u7 Z1130 7),Z4119,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1812,(R Z2487 u110 110)⟩,⟨⟨(R Z628 u69 69),Z3756,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1414,(R u7 Z1977 7),Z2690⟩,⟨⟨Z790,Z3948,Z790,Z790⟩,Z1536,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z2840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u117 Z2846 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R Z814 u25 25) u49 49) u145 145),Z3955,(R (R (R Z814 u25 25) u49 49) u145 145),(R (R (R Z814 u25 25) u49 49) u145 145)⟩,(R u27 Z1541 27),Z2201⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3231,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R (R (R Z976 u28 28) u52 52) u148 148),Z4034,(R (R (R Z976 u28 28) u52 52) u148 148),(R (R (R Z976 u28 28) u52 52) u148 148)⟩,(R u65 Z1681 65),Z2387⟩,⟨⟨(R u27 Z484 27),Z3425,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u71 Z1148 71),Z4125,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R (R (R Z1825 u44 44) u52 52) u164 164),(R u121 (R u117 Z2525 117) 121)⟩,⟨⟨(R u6 Z638 6),Z3817,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1419,(R u71 Z1994 71),Z2695⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2886,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z854,Z3974,Z854,Z854⟩,(R Z1581 u91 91),Z2254⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3296,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z999,Z4053,Z999,Z999⟩,Z1720,Z2411⟩,⟨⟨Z532,Z3498,Z532,Z532⟩,⟨Z1186,Z4147,Z1186,Z1186⟩,Z1847,Z2580⟩,⟨⟨(R u7 Z688 7),Z3897,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1456,Z2028,(R (R u117 Z2748 117) u125 125)⟩⟩,⟨⟨⟨Z161,Z2910,Z161,Z161⟩,⟨Z889,Z3994,Z889,Z889⟩,Z1614,Z2270⟩,⟨⟨(R u65 Z411 65),Z3318,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1057,Z4086,Z1057,Z1057⟩,Z1748,Z2431⟩,⟨⟨Z568,Z3603,Z568,Z568⟩,(R Z1263 u91 91),(R u117 Z1890 117),Z2626⟩,⟨⟨(R u71 Z729 71),Z3915,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1483,(R u121 Z2093 121),(R u126 (R u117 Z2787 117) 126)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3104 u122 122),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z921,Z4014,Z921,Z921⟩,Z1633,(R Z2328 u125 125)⟩,⟨⟨Z451,Z3376,Z451,Z451⟩,⟨(R u70 Z1100 70),Z4105,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1778,Z2469⟩,⟨⟨Z607,Z3670,Z607,Z607⟩,(R Z1318 u122 122),(R u70 Z1944 70),Z2679⟩,⟨⟨Z769,Z3933,Z769,Z769⟩,(R u126 Z1517 126),Z2152,Z2824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2857,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z828 65),Z3959,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u27 Z1546 27),Z2211⟩,⟨⟨(R u71 Z308 71),Z3247,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z981,Z4038,Z981,Z981⟩,Z1693,Z2392⟩,⟨⟨(R u27 Z493 27),Z3445,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u71 Z1155 71),Z4131,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1830,(R u121 (R u117 Z2532 117) 121)⟩,⟨⟨(R u6 Z650 6),Z3824,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1423 u91 91),(R u71 Z2002 71),Z2699⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2894,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z863,Z3980,Z863,Z863⟩,(R Z1585 u91 91),Z2258⟩,⟨⟨Z368,Z3300,Z368,Z368⟩,⟨Z1003,Z4057,Z1003,Z1003⟩,Z1725,Z2415⟩,⟨⟨(R (R (R Z552 u28 28) u44 44) u140 140),Z3517,(R (R (R Z552 u28 28) u44 44) u140 140),(R (R (R Z552 u28 28) u44 44) u140 140)⟩,⟨Z1196,Z4154,Z1196,Z1196⟩,Z1851,(R Z2589 u122 122)⟩,⟨⟨(R u7 Z697 7),Z3901,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1462,Z2038,Z2753⟩⟩,⟨⟨⟨Z187,(R u121 Z2944 121),Z187,Z187⟩,⟨Z897,Z3998,Z897,Z897⟩,Z1619,Z2276⟩,⟨⟨Z424,Z3323,Z424,Z424⟩,⟨(R u6 Z1071 6),Z4091,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1754,Z2435⟩,⟨⟨Z575,Z3633,Z575,Z575⟩,(R (R (R (R Z1292 u25 25) u28 28) u58 58) u154 154),Z1905,Z2639⟩,⟨⟨Z739,Z3919,Z739,Z739⟩,Z1492,(R u121 Z2102 121),Z2792⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R u61 (R Z3129 u53 53) 61) u62 62),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z937,Z4019,Z937,Z937⟩,Z1637,Z2334⟩,⟨⟨Z459,Z3384,Z459,Z459⟩,⟨Z1110,Z4110,Z1110,Z1110⟩,Z1794,Z2480⟩,⟨⟨Z613,Z3696,Z613,Z613⟩,(R u27 Z1339 27),Z1958,Z2683⟩,⟨⟨Z777,Z3940,Z777,Z777⟩,(R u126 Z1522 126),(R (R Z2166 u110 110) u122 122),(R u117 Z2833 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2869,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z835 65),Z3964,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1558,(R Z2219 u123 123)⟩,⟨⟨(R u71 Z312 71),(R (R Z3260 u123 123) u125 125),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z986,Z4042,Z986,Z986⟩,Z1699,Z2396⟩,⟨⟨Z507,Z3470,Z507,Z507⟩,⟨Z1168,Z4136,Z1168,Z1168⟩,Z1835,(R (R (R (R Z2563 u49 49) u52 52) u58 58) u178 178)⟩,⟨⟨(R u70 Z661 70),Z3866,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1428,Z2011,(R u117 Z2732 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2899,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z873,Z3984,Z873,Z873⟩,Z1590,Z2262⟩,⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),(R u126 Z3304 126),(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,⟨(R u117 Z1034 117),Z4077,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1733,Z2420⟩,⟨⟨Z557,Z3545,Z557,Z557⟩,⟨Z1210,Z4164,Z1210,Z1210⟩,(R (R Z1876 u5 5) u53 53),Z2594⟩,⟨⟨(R Z709 u143 143),Z3905,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1471,Z2049,(R (R Z2778 u53 53) u62 62)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3096,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z902,Z4002,Z902,Z902⟩,Z1623,Z2313⟩,⟨⟨Z433,Z3352,Z433,Z433⟩,⟨(R u6 Z1077 6),Z4095,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1763,Z2450⟩,⟨⟨Z580,Z3644,Z580,Z580⟩,Z1297,(R u6 Z1921 6),(R Z2644 u123 123)⟩,⟨⟨Z749,Z3923,Z749,Z749⟩,Z1508,(R u121 Z2109 121),(R u126 Z2797 126)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u126 (R (R (R Z3207 u110 110) u122 122) u125 125) 126),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z950 u91 91),Z4023,(R Z950 u91 91),(R Z950 u91 91)⟩,(R u1 Z1644 1),(R Z2352 u62 62)⟩,⟨⟨Z468,Z3390,Z468,Z468⟩,⟨(R u7 Z1120 7),Z4115,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1799,(R Z2484 u110 110)⟩,⟨⟨Z622,Z3749,Z622,Z622⟩,(R (R (R (R u27 Z1347 27) u28 28) u59 59) u155 155),(R u7 Z1971 7),Z2687⟩,⟨⟨Z786,Z3945,Z786,Z786⟩,Z1528,Z2170,Z2837⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z2882 u52 52) u184 184),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z847,Z3968,Z847,Z847⟩,Z1569,Z2250⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u126 Z3292 126),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z992,Z4049,Z992,Z992⟩,Z1707,Z2406⟩,⟨⟨(R Z526 u91 91),Z3488,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨Z1176,Z4141,Z1176,Z1176⟩,Z1841,Z2568⟩,⟨⟨(R u70 Z673 70),Z3871,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u61 Z1443 61),Z2019,(R u117 Z2739 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2906,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z880,Z3990,Z880,Z880⟩,(R (R (R Z1610 u28 28) u64 64) u160 160),Z2266⟩,⟨⟨(R u65 Z403 65),Z3309,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u117 Z1043 117),Z4081,(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1743,Z2425⟩,⟨⟨Z564,Z3550,Z564,Z564⟩,(R u121 Z1251 121),(R u117 Z1881 117),(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨(R u71 Z721 71),Z3911,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1479 u125 125),Z2060,(R u117 Z2783 117)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3100 u122 122) u123 123),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u27 Z909 27),Z4008,(R u27 Z909 27),(R u27 Z909 27)⟩,Z1628,(R (R Z2323 u110 110) u125 125)⟩,⟨⟨Z442,Z3359,Z442,Z442⟩,⟨(R u70 Z1093 70),Z4101,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1773,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z592,Z3661,Z592,Z592⟩,Z1303,(R Z1926 u166 166),Z2675⟩,⟨⟨Z758,Z3927,Z758,Z758⟩,Z1512,(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z2813⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3211,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z957,Z4028,Z957,Z957⟩,(R u65 Z1673 65),Z2383⟩,⟨⟨(R u27 Z477 27),Z3417,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u71 Z1139 71),Z4120,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R (R (R Z1820 u44 44) u52 52) u164 164),(R u121 Z2516 121)⟩,⟨⟨(R Z631 u69 69),Z3757,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1415,(R u7 Z1978 7),Z2691⟩,⟨⟨Z791,Z3951,Z791,Z791⟩,Z1537,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z2841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u117 Z2847 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z821 65),Z3956,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1543,Z2203⟩,⟨⟨(R u71 Z301 71),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R (R (R Z977 u28 28) u52 52) u148 148),Z4035,(R (R (R Z977 u28 28) u52 52) u148 148),(R (R (R Z977 u28 28) u52 52) u148 148)⟩,(R u65 Z1682 65),Z2388⟩,⟨⟨(R u27 Z486 27),Z3427,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨(R u71 Z1150 71),Z4126,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1827,(R u121 Z2528 121)⟩,⟨⟨(R u6 Z644 6),Z3818,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1420,(R u71 Z1997 71),Z2696⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2889,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z856,Z3977,Z856,Z856⟩,(R Z1582 u91 91),Z2255⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3297,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1000,Z4054,Z1000,Z1000⟩,Z1721,Z2412⟩,⟨⟨Z538,Z3500,Z538,Z538⟩,⟨Z1187,Z4149,Z1187,Z1187⟩,Z1848,Z2583⟩,⟨⟨(R u7 Z691 7),Z3898,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1457,Z2033,(R (R u117 Z2750 117) u125 125)⟩⟩,⟨⟨⟨Z162,Z2911,Z162,Z162⟩,⟨Z892,Z3995,Z892,Z892⟩,Z1615,Z2272⟩,⟨⟨(R u65 Z412 65),Z3319,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1060 6),Z4087,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1749,Z2432⟩,⟨⟨Z569,Z3610,Z569,Z569⟩,Z1269,(R u117 Z1892 117),Z2627⟩,⟨⟨(R u71 Z730 71),Z3916,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1484,(R u121 Z2096 121),(R u126 (R u117 Z2788 117) 126)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u61 (R u57 Z3117 57) 61),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z925,Z4015,Z925,Z925⟩,Z1634,Z2330⟩,⟨⟨Z453,Z3378,Z453,Z453⟩,⟨(R u70 Z1102 70),Z4106,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1780,Z2470⟩,⟨⟨Z609,Z3689,Z609,Z609⟩,(R Z1319 u122 122),(R u70 Z1947 70),Z2680⟩,⟨⟨Z771,Z3934,Z771,Z771⟩,Z1518,Z2158,(R Z2829 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2859,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z830 65),Z3960,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u27 Z1547 27),Z2214⟩,⟨⟨(R u71 Z309 71),Z3257,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z983,Z4039,Z983,Z983⟩,Z1695,Z2393⟩,⟨⟨Z496,Z3446,Z496,Z496⟩,⟨(R u71 Z1156 71),Z4132,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1831,Z2541⟩,⟨⟨(R u6 Z651 6),Z3825,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1424 u91 91),(R u71 Z2003 71),(R u117 Z2727 117)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2896,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z866,Z3981,Z866,Z866⟩,(R Z1586 u91 91),Z2259⟩,⟨⟨(R u1 Z370 1),(R u126 Z3301 126),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1004,Z4059,Z1004,Z1004⟩,Z1727,Z2416⟩,⟨⟨(R (R (R Z553 u28 28) u44 44) u140 140),Z3519,(R (R (R Z553 u28 28) u44 44) u140 140),(R (R (R Z553 u28 28) u44 44) u140 140)⟩,⟨Z1200,Z4155,Z1200,Z1200⟩,Z1852,(R Z2591 u122 122)⟩,⟨⟨(R u7 Z703 7),Z3902,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1465,Z2042,Z2765⟩⟩,⟨⟨⟨Z188,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z188,Z188⟩,⟨Z898,Z3999,Z898,Z898⟩,Z1620,(R u61 Z2279 61)⟩,⟨⟨Z425,Z3327,Z425,Z425⟩,⟨(R u6 Z1073 6),Z4092,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1757,Z2437⟩,⟨⟨Z577,Z3635,Z577,Z577⟩,(R (R (R (R Z1293 u25 25) u28 28) u58 58) u154 154),(R u6 Z1912 6),(R Z2641 u123 123)⟩,⟨⟨Z743,Z3920,Z743,Z743⟩,Z1493,(R u121 Z2104 121),(R u126 Z2793 126)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u126 Z3199 126),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z945 u91 91),Z4020,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1638,Z2336⟩,⟨⟨Z460,Z3385,Z460,Z460⟩,⟨(R u7 Z1113 7),Z4112,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1795,Z2481⟩,⟨⟨Z616,Z3743,Z616,Z616⟩,(R (R (R (R u27 (R Z1344 u25 25) 27) u28 28) u59 59) u155 155),(R u7 Z1965 7),Z2684⟩,⟨⟨Z778,Z3941,Z778,Z778⟩,(R u126 Z1523 126),(R Z2167 u122 122),(R u117 Z2834 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2875,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z837 65),Z3965,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1562,(R Z2220 u123 123)⟩,⟨⟨(R u71 Z313 71),(R Z3261 u125 125),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z989,Z4044,Z989,Z989⟩,Z1701,Z2399⟩,⟨⟨Z513,Z3471,Z513,Z513⟩,⟨Z1170,Z4137,Z1170,Z1170⟩,Z1837,(R (R (R (R Z2565 u49 49) u52 52) u58 58) u178 178)⟩,⟨⟨(R u70 Z664 70),Z3867,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1431,Z2013,(R u117 Z2733 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2900,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z875,Z3987,Z875,Z875⟩,Z1595,Z2263⟩,⟨⟨(R u65 Z396 65),(R u126 Z3305 126),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u117 Z1037 117),Z4078,(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1736,Z2421⟩,⟨⟨Z559,Z3546,Z559,Z559⟩,⟨Z1212,Z4166,Z1212,Z1212⟩,(R (R Z1878 u5 5) u53 53),Z2613⟩,⟨⟨(R u71 Z714 71),Z3906,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1476 u125 125),Z2051,(R u117 Z2780 117)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3097,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u27 Z903 27),Z4003,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1625,Z2315⟩,⟨⟨Z434,Z3353,Z434,Z434⟩,⟨(R u70 Z1086 70),Z4096,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1768,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z583,Z3645,Z583,Z583⟩,Z1298,(R u6 Z1923 6),(R Z2645 u123 123)⟩,⟨⟨Z751,Z3924,Z751,Z751⟩,Z1509,Z2112,Z2806⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u126 (R (R Z3208 u110 110) u125 125) 126),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z951,Z4024,Z951,Z951⟩,(R u1 Z1647 1),(R Z2353 u62 62)⟩,⟨⟨Z469,Z3412,Z469,Z469⟩,⟨(R u7 Z1127 7),Z4116,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1803,(R Z2485 u110 110)⟩,⟨⟨Z625,Z3750,Z625,Z625⟩,Z1412,(R u7 Z1973 7),Z2688⟩,⟨⟨Z787,Z3946,Z787,Z787⟩,Z1534,Z2188,Z2838⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z2883 u64 64) u184 184),Z35,Z35⟩,⟨Z849,Z3971,Z849,Z849⟩,Z1570,Z2251⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u126 Z3293 126),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z993,Z4050,Z993,Z993⟩,Z1710,Z2408⟩,⟨⟨Z527,Z3489,Z527,Z527⟩,⟨Z1178,Z4143,Z1178,Z1178⟩,Z1842,Z2570⟩,⟨⟨(R u70 Z676 70),Z3872,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u61 Z1444 61),Z2022,(R u117 Z2742 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2907,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z882,Z3991,Z882,Z882⟩,(R (R Z1611 u64 64) u160 160),Z2267⟩,⟨⟨(R u65 Z405 65),Z3310,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u117 Z1045 117),Z4082,(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1744,Z2427⟩,⟨⟨Z565,Z3551,Z565,Z565⟩,(R u121 Z1252 121),Z1883,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R u71 Z723 71),Z3912,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1480 u125 125),Z2061,(R u126 (R u117 Z2784 117) 126)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z3101 u122 122) u123 123),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z911,Z4009,Z911,Z911⟩,Z1629,(R (R Z2325 u110 110) u125 125)⟩,⟨⟨Z443,Z3372,Z443,Z443⟩,⟨(R u70 Z1095 70),Z4102,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1774,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z601 u5 5),Z3663,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1307,(R u70 Z1935 70),Z2676⟩,⟨⟨Z760,Z3928,Z760,Z760⟩,Z1513,(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z2814⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u61 Z3225 61),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z963,Z4029,Z963,Z963⟩,(R u65 Z1675 65),Z2384⟩,⟨⟨Z478,Z3420,Z478,Z478⟩,⟨(R u71 Z1142 71),Z4122,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R (R Z1821 u44 44) u164 164),(R u121 (R u117 Z2519 117) 121)⟩,⟨⟨(R Z632 u69 69),Z3810,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1416,(R u71 Z1988 71),Z2692⟩,⟨⟨Z792,Z3952,Z792,Z792⟩,Z1538,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u117 Z2843 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2161839 ok2161839)
