import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib
namespace Q7.Orbit000356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 24 z).toNat +
  (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 24) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,mult] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;> rcases Bool.eq_false_or_eq_true (adjacent 24 z) with b|b <;> rcases Bool.eq_false_or_eq_true (adjacent 40 z) with c|c <;> rcases Bool.eq_false_or_eq_true (adjacent 48 z) with d|d <;>
      simp only [a,b,c,d,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) := ∀ z ∈ columns true, ¬bad w z = true
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,24,40,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) = 16 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0,24,40,48]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 24 (by decide)
  have h2 := bound 40 (by decide)
  have h3 := bound 48 (by decide)
  exact List.countP_eq_zero.mp (show (columns true).countP (bad w) = 0 by omega)
end Q7.Orbit000356
namespace Q7.Orbit000356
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
    (ports : Ports p a b c d e len = [0,24,40,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit000356
namespace Cert000356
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
end Cert000356
namespace Cert000356
open Q7.Orbit000356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,24,40,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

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
  forced : ∀ x, x ∈ columns true → 2 ≤ mult x → ¬present f x
  filled : ∀ x, x ∈ columns true → mult x = 0 → present f x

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
theorem forcedC (x s : Nat) (h : x ∈ columns true ∧ 2 ≤ mult x ∧ s < 2) :
    Valid f (neg (slot x s)) := by
  apply negOk
  intro yes
  apply m.forced x h.1 h.2.1
  have := h.2.2
  rcases (show s = 0 ∨ s = 1 by omega) with rfl|rfl
  · exact Or.inl yes
  · exact Or.inr yes
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem filledC (x : Nat) (h : x ∈ columns true ∧ mult x = 0) :
    Valid f (both x) := by
  exact (m.filled x h.1 h.2).elim (fun a => left (posOk a)) (fun a => right (posOk a))
end Model
end Cert000356
namespace Q7.Orbit000356
open Cert000356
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
end Q7.Orbit000356
namespace Q7.Orbit000356
open Cert000356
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
end Q7.Orbit000356
namespace Q7.Orbit000356
open Cert000356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 24 40 48 = [0, 0, 0, 3, 5, 6] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,?_,?_⟩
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
  · intro x hx h2 yes
    have bx := List.mem_range.mp (List.mem_filter.mp hx).1
    have mem := (h.present_iff bx).mp yes
    apply cut true x hx
    simp [bad,mem,h2]
  · intro x hx h0
    have bx := List.mem_range.mp (List.mem_filter.mp hx).1
    apply (h.present_iff bx).mpr
    apply Classical.byContradiction
    intro no
    apply cut true x hx
    simp [bad,no,h0]
end Q7.Orbit000356
namespace Q7.Orbit000356
open Cert000356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 24, 40, 48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit000356

open Q7.Orbit000356 Cert000356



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
private def s700597 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008928926440472734) (lf 57349) (lf 57349)) (node (lf 31337759301653) (lf 69827243728959) (lf 31337759301653) (lf 31337759301653)) (node (lf 105015240155303) (lf 3228003) (lf 105015240155303) (lf 105015240155303)) (lf 12027736550504451858438)) (node (node (lf 40133852209157) (lf 62129454227497) (lf 40133852209157) (lf 40133852209157)) (node (lf 1302559) (lf 3350935) (lf 1302559) (lf 1302559)) (node (lf 16443154597) (lf 3408255) (lf 16443154597) (lf 16443154597)) (lf 52232104534031)) (node (node (lf 42334217805837) (lf 110621361574202983892762670) (lf 42334217805837) (lf 42334217805837)) (node (lf 55528357404677) (lf 3490079) (lf 55528357404677) (lf 55528357404677)) (lf 1531963) (lf 14564368533)) (node (node (lf 1187857) (lf 13798732086666477748278) (lf 1187857) (lf 1187857)) (node (lf 792726454291169416) (lf 3195205) (lf 792726454291169416) (lf 792726454291169416)) (lf 140200686117023) (lf 136903761928345))) (node (node (node (lf 2483200005) (lf 194620672491620) (lf 2483200005) (lf 2483200005)) (node (lf 101715094462613) (lf 140204578824415) (lf 101715094462613) (lf 101715094462613)) (node (lf 106114751783085) (lf 3309929) (lf 106114751783085) (lf 106114751783085)) (lf 57729259970569)) (node (node (lf 110511187370117) (lf 7449960523) (lf 110511187370117) (lf 110511187370117)) (node (lf 105014032031895) (lf 3326217) (lf 105014032031895) (lf 105014032031895)) (node (lf 12416639127) (lf 1835104) (lf 12416639127) (lf 12416639127)) (lf 13893165199)) (node (node (lf 95118293049477) (lf 140203773255855) (lf 95118293049477) (lf 95118293049477)) (node (lf 25841275035655) (lf 3506473) (lf 25841275035655) (lf 25841275035655)) (lf 16845856923) (lf 7986667543)) (node (node (lf 6493974569610265067656) (lf 2039929) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 102816082665643) (lf 3195211) (lf 102816082665643) (lf 102816082665643)) (lf 175926223028280) (lf 8389402715))) (node (node (node (lf 1543577607) (lf 107598678076773038304034852) (lf 1543577607) (lf 1543577607)) (node (lf 32437673631771) (lf 141304358969569) (lf 32437673631771) (lf 32437673631771)) (node (lf 132504104607913) (lf 3539313) (lf 132504104607913) (lf 132504104607913)) (lf 43435877294091)) (node (node (lf 2885804043) (lf 68726792478797) (lf 2885804043) (lf 2885804043)) (node (lf 123705863954589) (lf 3522833) (lf 123705863954589) (lf 123705863954589)) (lf 35737953542185) (lf 16174915785)) (node (node (lf 25840603766799) (lf 140753663541424) (lf 25840603766799) (lf 25840603766799)) (node (lf 127004935774343) (lf 3522863) (lf 127004935774343) (lf 127004935774343)) (lf 16979959965) (lf 53332287348761)) (node (node (lf 117108525703317) (lf 9445854497302812229816) (lf 117108525703317) (lf 117108525703317)) (node (lf 1351139264859291684) (lf 3539279) (lf 1351139264859291684) (lf 1351139264859291684)) (lf 42336097181701) (lf 12839492374438240485404))) (node (node (node (lf 13355835527) (lf 108203214782563847118569510) (lf 13355835527) (lf 13355835527)) (node (lf 102265051635850) (lf 9482770506747171700928) (lf 102265051635850) (lf 102265051635850)) (node (lf 1482805) (lf 3539321) (lf 1482805) (lf 1482805)) (lf 5167996941)) (node (node (lf 7453250302387237781643) (lf 69826572574827) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 123708011454609) (lf 3473689) (lf 123708011454609) (lf 123708011454609)) (lf 101717107875993) (lf 185823505596500)) (node (node (lf 87420906365063) (lf 139104664461525) (lf 87420906365063) (lf 87420906365063)) (node (lf 57727112224777) (lf 3359035) (lf 57727112224777) (lf 57727112224777)) (lf 69823216705583) (lf 103972048106303450790821912)) (node (node (lf 10256777044238889312262) (lf 140204713140411) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 25841409253391) (lf 3244381) (lf 25841409253391) (lf 25841409253391)) (lf 125907840311429) (lf 52232641437727)))) (node (node (node (node (lf 1106053) (lf 193520556818520) (lf 1106053) (lf 1106053)) (node (lf 48932092846103) (lf 69826975096895) (lf 48932092846103) (lf 48932092846103)) (node (lf 131403384971431) (lf 3391845) (lf 131403384971431) (lf 131403384971431)) (lf 127008023060679)) (node (node (lf 40134926016521) (lf 66528037642313) (lf 40134926016521) (lf 40134926016521)) (node (lf 52231030431767) (lf 3449251) (lf 52231030431767) (lf 52231030431767)) (node (lf 3825655847) (lf 3539327) (lf 3825655847) (lf 3825655847)) (lf 61028197523471)) (node (node (lf 86321394720907) (lf 140203907735783) (lf 86321394720907) (lf 86321394720907)) (node (lf 10773348927599370608644) (lf 3260709) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 3959775259) (lf 1098997070629994644)) (node (node (lf 1224988445433233416) (lf 140204444672215) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1400875) (lf 3162439) (lf 1400875) (lf 1400875)) (lf 105015642808479) (lf 9150562459341049888920))) (node (node (node (lf 9463472261) (lf 15705358564) (lf 9463472261) (lf 9463472261)) (node (lf 101715631349909) (lf 140203773386943) (lf 101715631349909) (lf 101715631349909)) (node (lf 97318524493969) (lf 3457387) (lf 97318524493969) (lf 97318524493969)) (lf 12101532526851584983048)) (node (node (lf 110512261177481) (lf 7181262891) (lf 110512261177481) (lf 110512261177481)) (node (lf 122606218043535) (lf 3178765) (lf 122606218043535) (lf 122606218043535)) (node (lf 16577454263) (lf 2080894) (lf 16577454263) (lf 16577454263)) (lf 8781650092016033906830)) (node (node (lf 6346382602072256233604) (lf 9372026984762097385646) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 56627600613383) (lf 3309867) (lf 56627600613383) (lf 56627600613383)) (lf 12550774941) (lf 16577667287)) (node (node (lf 46731190542357) (lf 66528306077785) (lf 46731190542357) (lf 46731190542357)) (node (lf 129204227498123) (lf 3342667) (lf 129204227498123) (lf 129204227498123)) (lf 17248559295) (lf 8389353501))) (node (node (node (lf 2617368583) (lf 134155788124324) (lf 2617368583) (lf 2617368583)) (node (lf 50029859659787) (lf 141304358772929) (lf 50029859659787) (lf 50029859659787)) (node (lf 8855301943827497320616) (lf 3342709) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 12175328519692063694858)) (node (node (lf 5033517067) (lf 62129722662989) (lf 5033517067) (lf 5033517067)) (node (lf 106113677910161) (lf 3277077) (lf 106113677910161) (lf 106113677910161)) (lf 66524279119913) (lf 16174915729)) (node (node (lf 43432789794827) (lf 68727597867061) (lf 43432789794827) (lf 43432789794827)) (node (lf 1035923583082487942) (lf 3277107) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 1135009372759752860) (lf 53332287332425)) (node (node (lf 954862087250813060) (lf 2056315) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1351139264859242508) (lf 3277139) (lf 1351139264859242508) (lf 1351139264859242508)) (lf 55531042086981) (lf 69825498701915))) (node (node (node (lf 7305658333200028598407) (lf 16577781959) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1946378261) (lf 9482761497348356702400) (lf 1946378261) (lf 1946378261)) (node (lf 3557072917) (lf 3244411) (lf 3557072917) (lf 3557072917)) (lf 59928551661581)) (node (node (lf 42332338626571) (lf 62129856897103) (lf 42332338626571) (lf 42332338626571)) (node (lf 8265006124671624773776) (lf 3244315) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115288703129) (lf 729173)) (node (node (lf 113810124972175) (lf 1135043461982617780) (lf 113810124972175) (lf 113810124972175)) (node (lf 10920940888539839889416) (lf 3277119) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 69823216672799) (lf 136903762043081)) (node (node (lf 118208171548823) (lf 139654822969530) (lf 118208171548823) (lf 118208171548823)) (node (lf 61026049810447) (lf 3244383) (lf 61026049810447) (lf 61026049810447)) (lf 1026937276964839556) (lf 105785658223678075989245982)))) (node (node (node (node (lf 1089541) (lf 15101321377) (lf 1089541) (lf 1089541)) (node (lf 48932092846089) (lf 14093884496544902398014) (lf 48932092846089) (lf 48932092846089)) (node (lf 131403384938639) (lf 3539301) (lf 131403384938639) (lf 131403384938639)) (lf 1035945575865442438)) (node (node (lf 84122371432583) (lf 108807751488355205487820840) (lf 84122371432583) (lf 84122371432583)) (node (lf 10551960982613777399830) (lf 3547567) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228309015) (lf 1294366) (lf 4228309015) (lf 4228309015)) (lf 12322920480632667160590)) (node (node (lf 112710479093899) (lf 140203907735727) (lf 112710479093899) (lf 112710479093899)) (node (lf 99517145063557) (lf 3211559) (lf 99517145063557) (lf 99517145063557)) (lf 1564859) (lf 7986683991)) (node (node (lf 9731956877) (lf 136905775308983) (lf 9731956877) (lf 9731956877)) (node (lf 32438613270539) (lf 3293511) (lf 32438613270539) (lf 32438613270539)) (lf 9371810785588751548590) (lf 1007707))) (node (node (node (lf 10000375941) (lf 7047258181) (lf 10000375941) (lf 10000375941)) (node (lf 6789122479188201341064) (lf 9445881521099197104318) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 132503030849681) (lf 3244399) (lf 132503030849681) (lf 132503030849681)) (lf 14564270279)) (node (node (lf 7379454317793767399558) (lf 16040943787) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8191075032088930599054) (lf 3244303) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 9076653869361651826838) (lf 13893214353)) (node (node (lf 7527046286980976582788) (lf 1657386792662171752) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 10846928735012546469894) (lf 3457325) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 12953493661) (lf 14967038103)) (node (node (lf 46732801122309) (lf 13872496543863466033208) (lf 46732801122309) (lf 46732801122309)) (node (lf 837765199746654346) (lf 3457357) (lf 837765199746654346) (lf 837765199746654346)) (lf 17248559289) (lf 8389402701))) (node (node (node (lf 4765048839) (lf 7047274567) (lf 4765048839) (lf 4765048839)) (node (lf 10404369013426501156891) (lf 141304224686305) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 450613) (lf 3277175) (lf 450613) (lf 450613)) (lf 129206509461643)) (node (node (lf 11476770955) (lf 62129722466349) (lf 11476770955) (lf 11476770955)) (node (lf 106113677893785) (lf 3211543) (lf 106113677893785) (lf 106113677893785)) (lf 66524816023577) (lf 16175079569)) (node (node (lf 43433863536647) (lf 13724936103172250435636) (lf 43433863536647) (lf 43433863536647)) (node (lf 31338833174565) (lf 3473717) (lf 31338833174565) (lf 31338833174565)) (lf 69823350956091) (lf 48933972287513)) (node (node (lf 30238650343447) (lf 68727732002907) (lf 30238650343447) (lf 30238650343447)) (node (lf 95119232770189) (lf 3424599) (lf 95119232770189) (lf 95119232770189)) (lf 11953940565910847266820) (lf 53332690001951))) (node (node (node (lf 40133315338247) (lf 66528037642343) (lf 40133315338247) (lf 40133315338247)) (node (lf 88521223397517) (lf 3219847) (lf 88521223397517) (lf 88521223397517)) (node (lf 1515701) (lf 3375485) (lf 1515701) (lf 1515701)) (lf 13758980237)) (node (node (lf 15944059559941) (lf 62129856700463) (lf 15944059559941) (lf 15944059559941)) (node (lf 29140078370853) (lf 3391773) (lf 29140078370853) (lf 29140078370853)) (lf 136901614280857) (lf 696389)) (node (node (lf 113811198697611) (lf 69827109511271) (lf 113811198697611) (lf 113811198697611)) (node (lf 101716168335525) (lf 3375425) (lf 101716168335525) (lf 101716168335525)) (lf 106115691405487) (lf 136904298930389)) (node (node (lf 100615985488007) (lf 8389566573) (lf 100615985488007) (lf 100615985488007)) (node (lf 11142112669538808283150) (lf 3408225) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 43435608825863) (lf 140202833862863)))) (node (node (node (node (lf 4630585349) (lf 1153045214564909216) (lf 4630585349) (lf 4630585349)) (node (lf 84628054252196339615170568) (lf 141304358953151) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 8781505959783715651726) (lf 3539303) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 57730333745223)) (node (node (lf 110512261111943) (lf 8255283307) (lf 110512261111943) (lf 110512261111943)) (node (lf 88521357582479) (lf 3490055) (lf 88521357582479) (lf 88521357582479)) (node (lf 7986405399) (lf 1572928) (lf 7986405399) (lf 7986405399)) (lf 14966972619)) (node (node (lf 112709673787525) (lf 131407411798191) (lf 112709673787525) (lf 112709673787525)) (node (lf 1026919682362613892) (lf 3326247) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 12819325083) (lf 7986733143)) (node (node (lf 9731940489) (lf 135805189939383) (lf 9731940489) (lf 9731940489)) (node (lf 58827026554891) (lf 3424585) (lf 58827026554891) (lf 58827026554891)) (lf 175926223028280) (lf 8255135819))) (node (node (node (lf 13221798021) (lf 7315693605) (lf 13221798021) (lf 13221798021)) (node (lf 7969822190145161576584) (lf 141304359002353) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 106114751766673) (lf 3441009) (lf 106114751766673) (lf 106114751766673)) (lf 972888033719779464)) (node (node (lf 1812045835) (lf 1126030764498567338) (lf 1812045835) (lf 1812045835)) (node (lf 8191210140077751713934) (lf 3408145) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 66524816023607) (lf 16175079631)) (node (node (lf 43431850270731) (lf 202317723697256) (lf 43431850270731) (lf 43431850270731)) (node (lf 96218610196615) (lf 3408175) (lf 96218610196615) (lf 96218610196615)) (lf 16980123805) (lf 9076798002144061472918)) (node (node (lf 10182981059645284720644) (lf 136905775554777) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 59926403964965) (lf 3408207) (lf 59926403964965) (lf 59926403964965)) (lf 9445602264933327044768) (lf 5704884253))) (node (node (node (lf 11208302727) (lf 7449927719) (lf 11208302727) (lf 11208302727)) (node (lf 102815008792731) (lf 141303956250817) (lf 102815008792731) (lf 102815008792731)) (node (lf 1499317) (lf 3424633) (lf 1499317) (lf 1499317)) (lf 5167996997)) (node (node (lf 13624270987) (lf 68726792233005) (lf 13624270987) (lf 13624270987)) (node (lf 123708011454621) (lf 3326231) (lf 123708011454621) (lf 123708011454621)) (lf 94300641405253634983526424) (lf 1080987069697294480)) (node (node (lf 81605370723245044522893318) (lf 139104933028053) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 57728185999399) (lf 3211577) (lf 57728185999399) (lf 57728185999399)) (lf 35738356146207) (lf 66526963769369)) (node (node (lf 47830836371463) (lf 69827243499579) (lf 47830836371463) (lf 47830836371463)) (node (lf 11611185293) (lf 3277145) (lf 11611185293) (lf 11611185293)) (lf 112713432342661) (lf 69825364451407))) (node (node (node (lf 13745036271621) (lf 66527500754985) (lf 13745036271621) (lf 13745036271621)) (node (lf 10805813397) (lf 3285391) (lf 10805813397) (lf 10805813397)) (node (lf 1482917) (lf 3473789) (lf 1482917) (lf 1482917)) (lf 52232104534087)) (node (node (lf 42333143965709) (lf 69826438291535) (lf 42333143965709) (lf 42333143965709)) (node (lf 55528894308389) (lf 3359007) (lf 55528894308389) (lf 55528894308389)) (lf 136901614182553) (lf 5704818709)) (node (node (lf 113811198828687) (lf 66528440148023) (lf 113811198828687) (lf 113811198828687)) (node (lf 101716168335497) (lf 3506497) (lf 101716168335497) (lf 101716168335497)) (lf 106115691372703) (lf 136903762026649)) (node (node (lf 963857191877664902) (lf 16980599029) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 11142328850567594819598) (lf 3514795) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 56630687948871) (lf 122609976598687))))) (node (node (node (node (node (lf 90117) (lf 1144036915261587614) (lf 90117) (lf 90117)) (node (lf 48929945346069) (lf 69827243663423) (lf 48929945346069) (lf 48929945346069)) (node (lf 97318524477583) (lf 3260771) (lf 97318524477583) (lf 97318524477583)) (lf 12027736550504854511622)) (node (node (lf 40134925950981) (lf 66527500738633) (lf 40134925950981) (lf 40134925950981)) (node (lf 34636696870935) (lf 3391749) (lf 34636696870935) (lf 34636696870935)) (node (lf 16443154581) (lf 3441023) (lf 16443154581) (lf 16443154581)) (lf 61028197556239)) (node (node (lf 81000833945388945089052676) (lf 140203907735787) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 55528894275589) (lf 3522847) (lf 55528894275589) (lf 55528894275589)) (lf 4228341803) (lf 16443416773)) (node (node (lf 9346855575561) (lf 13798705064517816729654) (lf 9346855575561) (lf 9346855575561)) (node (lf 828755251310133384) (lf 3260741) (lf 828755251310133384) (lf 828755251310133384)) (lf 105015911243935) (lf 9150593986187843240136))) (node (node (node (lf 4630683653) (lf 1892581) (lf 4630683653) (lf 4630683653)) (node (lf 101715094462601) (lf 140204578693311) (lf 101715094462601) (lf 101715094462601)) (node (lf 97318524526737) (lf 3342697) (lf 97318524526737) (lf 97318524526737)) (lf 57730333745161)) (node (node (lf 110512261111941) (lf 7449960491) (lf 110512261111941) (lf 110512261111941)) (node (lf 122606218076311) (lf 3358987) (lf 122606218076311) (lf 122606218076311)) (node (lf 16577405111) (lf 1966192) (lf 16577405111) (lf 16577405111)) (lf 16040845519)) (node (node (lf 112710479093893) (lf 9372026984762366017742) (lf 112710479093893) (lf 112710479093893)) (node (lf 56628003282983) (lf 3522857) (lf 56628003282983) (lf 56628003282983)) (lf 12953542829) (lf 103367511432038939215052822)) (node (node (lf 1220629) (lf 66528440393785) (lf 1220629) (lf 1220629)) (node (lf 96218878664843) (lf 3244363) (lf 96218878664843) (lf 96218878664843)) (lf 21475369016) (lf 6510305309))) (node (node (node (lf 2617319431) (lf 16443547845) (lf 2617319431) (lf 2617319431)) (node (lf 50029859676187) (lf 141304358969537) (lf 50029859676187) (lf 50029859676187)) (node (lf 132503030800529) (lf 3178869) (lf 132503030800529) (lf 132503030800529)) (lf 50032947060747)) (node (node (lf 5033287691) (lf 68726792478765) (lf 5033287691) (lf 5033287691)) (node (lf 88521357598865) (lf 3178773) (lf 88521357598865) (lf 88521357598865)) (lf 35737953542169) (lf 13758963857)) (node (node (lf 43432789811215) (lf 2007157) (lf 43432789811215) (lf 43432789811215)) (node (lf 100617059360903) (lf 3162419) (lf 100617059360903) (lf 100617059360903)) (lf 864793395117523100) (lf 66526426882121)) (node (node (lf 99516071190661) (lf 1121531563521802424) (lf 99516071190661) (lf 99516071190661)) (node (lf 11068532857727317475340) (lf 3162451) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 55531042054213) (lf 12839492371139302883356))) (node (node (node (lf 11208417415) (lf 16577847527) (lf 11208417415) (lf 11208417415)) (node (lf 102265185853578) (lf 9482770506747171569856) (lf 102265185853578) (lf 102265185853578)) (node (lf 3825639461) (lf 3187075) (lf 3825639461) (lf 3825639461)) (lf 59928551710733)) (node (node (lf 1155085) (lf 62129856929871) (lf 1155085) (lf 1155085)) (node (lf 7084274890716363292816) (lf 3490073) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 136901614297257) (lf 1761493)) (node (node (lf 96216999387271) (lf 139104664461493) (lf 96216999387271) (lf 96216999387271)) (node (lf 57728185999369) (lf 3391803) (lf 57728185999369) (lf 57728185999369)) (lf 69823216705567) (lf 123709622509769)) (node (node (lf 10256777044239291965446) (lf 139105067163835) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 61026049810471) (lf 3277149) (lf 61026049810471) (lf 61026049810471)) (lf 954875284611965060) (lf 69825364418591)))) (node (node (node (node (lf 1138821) (lf 15101321433) (lf 1138821) (lf 1138821)) (node (lf 31337759285257) (lf 69826438225983) (lf 31337759285257) (lf 31337759285257)) (node (lf 131404458746027) (lf 3424613) (lf 131404458746027) (lf 131404458746027)) (lf 118210990497927)) (node (node (lf 40134926082057) (lf 66528037642281) (lf 40134926082057) (lf 40134926082057)) (node (lf 52231030431759) (lf 3482023) (lf 52231030431759) (lf 52231030431759)) (node (lf 3825655831) (lf 1179664) (lf 3825655831) (lf 3825655831)) (lf 61029271330831)) (node (node (lf 95117487743115) (lf 132507192058063) (lf 95117487743115) (lf 95117487743115)) (node (lf 99517413531813) (lf 3309861) (lf 99517413531813) (lf 99517413531813)) (lf 8254873643) (lf 1761367)) (node (node (lf 149534722342924) (lf 140204444672183) (lf 149534722342924) (lf 149534722342924)) (node (lf 32438747504683) (lf 3211591) (lf 32438747504683) (lf 32438747504683)) (lf 140200551833775) (lf 9150593986187843141784))) (node (node (node (lf 10000343173) (lf 1876069) (lf 10000343173) (lf 10000343173)) (node (lf 119307280490633) (lf 9445881521099734106334) (lf 119307280490633) (lf 119307280490633)) (node (lf 132503030849705) (lf 3178861) (lf 132503030849705) (lf 132503030849705)) (lf 12101532535098123534344)) (node (node (lf 110512261243017) (lf 109412288176133265261412394) (lf 110512261243017) (lf 110512261243017)) (node (lf 122608365592727) (lf 3244301) (lf 122608365592727) (lf 122608365592727)) (lf 12282290327) (lf 13893214409)) (node (node (lf 7526974222789667537028) (lf 9372022478413690945710) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 30239724199943) (lf 3326251) (lf 30239724199943) (lf 30239724199943)) (lf 16980074669) (lf 14564384919)) (node (node (lf 29138736029701) (lf 66527500640313) (lf 29138736029701) (lf 29138736029701)) (node (lf 102816082649227) (lf 3375437) (lf 102816082649227) (lf 102816082649227)) (lf 106115691389105) (lf 6510256205))) (node (node (node (lf 4764852231) (lf 1892455) (lf 4764852231) (lf 4764852231)) (node (lf 50031738740763) (lf 141304224751857) (lf 50031738740763) (lf 50031738740763)) (node (lf 8855234388183685070992) (lf 3162487) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 129206509478091)) (node (node (lf 80396297311661228071944203) (lf 62129722662957) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 123705863954577) (lf 3293461) (lf 123705863954577) (lf 123705863954577)) (lf 66524279119897) (lf 16175079625)) (node (node (lf 43433863536651) (lf 66528306045013) (lf 43433863536651) (lf 43433863536651)) (node (lf 1035927981128999046) (lf 3309875) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 1564735) (lf 66526963769429)) (node (node (lf 954862087519248516) (lf 69827377979499) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 11879686315) (lf 3293523) (lf 11879686315) (lf 11879686315)) (lf 55530505150469) (lf 53332690034719))) (node (node (node (lf 1122313) (lf 16577781927) (lf 1122313) (lf 1122313)) (node (lf 1946378253) (lf 3162371) (lf 1946378253) (lf 1946378253)) (node (lf 7852171301) (lf 3277179) (lf 7852171301) (lf 7852171301)) (lf 7315496973)) (node (node (lf 24740957888523) (lf 62129856897071) (lf 24740957888523) (lf 24740957888523)) (node (lf 8265006124671624741008) (lf 3277083) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 136902151184565) (lf 5973385285)) (node (node (lf 113811198713999) (lf 1117027413064843444) (lf 113811198713999) (lf 113811198713999)) (node (lf 10920940896786378440712) (lf 3309887) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 69823216607263) (lf 119311441666201)) (node (node (lf 100615582834823) (lf 2072701) (lf 100615582834823) (lf 100615582834823)) (node (lf 34637770711055) (lf 3293535) (lf 34637770711055) (lf 34637770711055)) (lf 1630279) (lf 123710025162959)))) (node (node (node (node (lf 872488965) (lf 17248821465) (lf 872488965) (lf 872488965)) (node (lf 10330428896601853558792) (lf 14093884496544365527102) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 7010555477762724118670) (lf 3359079) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 1646665)) (node (node (lf 92918464454791) (lf 108807751456828358694338600) (lf 92918464454791) (lf 92918464454791)) (node (lf 10551960982613777399822) (lf 3358983) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 7986470967) (lf 1376296) (lf 7986470967) (lf 7986470967)) (lf 12322920488879339945998)) (node (node (lf 112711552835723) (lf 132507191861423) (lf 112711552835723) (lf 112711552835723)) (node (lf 125906229469349) (lf 3227943) (lf 125906229469349) (lf 125906229469349)) (lf 1532075) (lf 5973401623)) (node (node (lf 9731956873) (lf 140204310323415) (lf 9731956873) (lf 9731956873)) (node (lf 58827831877675) (lf 3342663) (lf 58827831877675) (lf 58827831877675)) (lf 9371810785588751548574) (lf 745499))) (node (node (node (lf 11074117765) (lf 7047258149) (lf 11074117765) (lf 11074117765)) (node (lf 7969714099905612644488) (lf 9445881518900173848766) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 106114751766697) (lf 3285391) (lf 106114751766697) (lf 106114751766697)) (lf 13490512009)) (node (node (lf 7379454317793767399556) (lf 16846250187) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8191210140627843104918) (lf 3293455) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1515577) (lf 15101190345)) (node (node (lf 1171471) (lf 1657386792662171752) (lf 1171471) (lf 1171471)) (node (lf 10847144912192706764806) (lf 3506477) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 16980123829) (lf 16577650887)) (node (node (lf 10182836931263069331460) (lf 113643491687329514818043960) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1053944578930204810) (lf 3490125) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 12953460897) (lf 6510190621))) (node (node (node (lf 79187223900077411688054791) (lf 7047274535) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 10404369013426366930954) (lf 141304224686273) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 483381) (lf 3309943) (lf 483381) (lf 483381)) (lf 128656686547147)) (node (node (lf 13624254603) (lf 68726792429645) (lf 13624254603) (lf 13624254603)) (node (lf 123705863938201) (lf 3227927) (lf 123705863938201) (lf 123705863938201)) (lf 66524279021593) (lf 1080987069697327304)) (node (node (lf 43433863667727) (lf 13724918087123332661300) (lf 43433863667727) (lf 43433863667727)) (node (lf 22542605918217) (lf 3522869) (lf 22542605918217) (lf 22542605918217)) (lf 35738356211759) (lf 66526426865689)) (node (node (lf 47830836387863) (lf 68727732002875) (lf 47830836387863) (lf 47830836387863)) (node (lf 11611234445) (lf 3539287) (lf 11611234445) (lf 11611234445)) (lf 11953940565911115702276) (lf 69825498701903))) (node (node (node (lf 22541666164743) (lf 62129454243913) (lf 22541666164743) (lf 22541666164743)) (node (lf 86322065875085) (lf 3227907) (lf 86322065875085) (lf 86322065875085)) (node (lf 12416622757) (lf 3391869) (lf 12416622757) (lf 12416622757)) (lf 13758931085)) (node (node (lf 24740152582149) (lf 69826438324303) (lf 24740152582149) (lf 24740152582149)) (node (lf 24741763391493) (lf 3473693) (lf 24741763391493) (lf 24741763391493)) (lf 106115288604825) (lf 958549)) (node (node (lf 96217938911367) (lf 69827109511255) (lf 96217938911367) (lf 96217938911367)) (node (lf 92919941079177) (lf 3408193) (lf 92919941079177) (lf 92919941079177)) (lf 106115691405471) (lf 123709622493337)) (node (node (lf 118208171532423) (lf 1711436586065756268) (lf 118208171532423) (lf 118208171532423)) (node (lf 11142328850567594852390) (lf 3440993) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 56630687899719) (lf 123710025097375)))) (node (node (node (node (lf 1409392645) (lf 843877) (lf 1409392645) (lf 1409392645)) (node (lf 10330573028832560988168) (lf 140204578889967) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 8781505959783715618958) (lf 3178857) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 48933166964745)) (node (node (lf 84122371432581) (lf 7315742795) (lf 84122371432581) (lf 84122371432581)) (node (lf 105014166282391) (lf 3178761) (lf 105014166282391) (lf 105014166282391)) (node (lf 93696104730989123407757334) (lf 1638472) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 16040714443)) (node (node (lf 95118293082253) (lf 140203773452495) (lf 95118293082253) (lf 95118293082253)) (node (lf 1026919682631049348) (lf 3408169) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 16845889723) (lf 6376054807)) (node (node (lf 11879456909) (lf 1144050661371723990) (lf 11879456909) (lf 11879456909)) (node (lf 10994736874783114616842) (lf 3457353) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 175926223028280) (lf 6107521051))) (node (node (node (lf 7231862348606289805445) (lf 7852564549) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7969822190145161560200) (lf 141304359002337) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 132504104607917) (lf 3457393) (lf 132504104607917) (lf 132504104607917)) (lf 1663051)) (node (node (lf 2885787659) (lf 68727060930667) (lf 2885787659) (lf 2885787659)) (node (lf 88521357631641) (lf 3440913) (lf 88521357631641) (lf 88521357631641)) (lf 31339772715033) (lf 15101190289)) (node (node (lf 17043571204103) (lf 17248952559) (lf 17043571204103) (lf 17043571204103)) (node (lf 127005338443943) (lf 3440943) (lf 127005338443943) (lf 127005338443943)) (lf 12148121757) (lf 1777753)) (node (node (lf 10182981059645553156100) (lf 136905775554745) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 59926403964941) (lf 3440975) (lf 59926403964941) (lf 59926403964941)) (lf 1613893) (lf 8389304349))) (node (node (node (lf 13355786375) (lf 7986798663) (lf 13355786375) (lf 13355786375)) (node (lf 102814874558603) (lf 141303956119745) (lf 102814874558603) (lf 102814874558603)) (node (lf 1532085) (lf 3449251) (lf 1532085) (lf 1532085)) (lf 59928551710789)) (node (node (lf 11476885643) (lf 110016824881924623630630988) (lf 11476885643) (lf 11476885643)) (node (lf 106113677861009) (lf 3375385) (lf 106113677861009) (lf 106113677861009)) (lf 106115288719529) (lf 712789)) (node (node (lf 87420906365067) (lf 139104933028021) (lf 87420906365067) (lf 87420906365067)) (node (lf 57727112241161) (lf 3277113) (lf 57727112241161) (lf 57727112241161)) (lf 69823350956079) (lf 66526426767385)) (node (node (lf 47832447049751) (lf 13946297033705294348346) (lf 47832447049751) (lf 47832447049751)) (node (lf 792728653582860428) (lf 3293529) (lf 792728653582860428) (lf 792728653582860428)) (lf 125908377215173) (lf 52232909873183))) (node (node (node (lf 22541129293829) (lf 57731273269289) (lf 22541129293829) (lf 22541129293829)) (node (lf 10805813389) (lf 3293443) (lf 10805813389) (lf 10805813389)) (node (lf 1482901) (lf 3539325) (lf 1482901) (lf 1482901)) (lf 61028197556295)) (node (node (lf 42334217707533) (lf 69826438291503) (lf 42334217707533) (lf 42334217707533)) (node (lf 55528088969221) (lf 3408159) (lf 55528088969221) (lf 55528088969221)) (lf 7084382990303170461848) (lf 7852433429)) (node (node (lf 7600770206283894702214) (lf 69826975162455) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 101716168319113) (lf 3522881) (lf 101716168319113) (lf 101716168319113)) (lf 140200686117047) (lf 136904298930377)) (node (node (lf 963870386017198214) (lf 140754468946164) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 91277957943849737030778894) (lf 3539297) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 47834057990151) (lf 140202699579551))))) (node (node (node (node (node (lf 90119) (lf 1843297) (lf 90119) (lf 90119)) (node (lf 31337759301641) (lf 69827243532351) (lf 31337759301641) (lf 31337759301641)) (node (lf 105015105904807) (lf 3309923) (lf 105015105904807) (lf 105015105904807)) (lf 127007486189767)) (node (node (lf 22541666230281) (lf 66527500738601) (lf 22541666230281) (lf 22541666230281)) (node (lf 34636696838159) (lf 3416479) (lf 34636696838159) (lf 34636696838159)) (node (lf 1499191) (lf 3473791) (lf 1499191) (lf 1499191)) (lf 61029271330887)) (node (node (lf 81000834017446539126980612) (lf 132507192090831) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 10773348923201055662084) (lf 3178789) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 4228341787) (lf 14295802005)) (node (node (lf 1224988445433233416) (lf 13798732086115580952630) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 828759099802173576) (lf 3293509) (lf 828759099802173576) (lf 828759099802173576)) (lf 140200551866543) (lf 8265118743802991411352))) (node (node (node (lf 4630814725) (lf 1925349) (lf 4630814725) (lf 4630814725)) (node (lf 119307280507017) (lf 140204310388959) (lf 119307280507017) (lf 119307280507017)) (node (lf 132503030849709) (lf 3359083) (lf 132503030849709) (lf 132503030849709)) (lf 12101532535098123534404)) (node (node (lf 92919001391241) (lf 8255266891) (lf 92919001391241) (lf 92919001391241)) (node (lf 122608365592731) (lf 3391755) (lf 122608365592731) (lf 122608365592731)) (node (lf 12819292327) (lf 2031736) (lf 12819292327) (lf 12819292327)) (lf 14966972559)) (node (node (lf 112711552835717) (lf 8855513644349823500462) (lf 112711552835717) (lf 112711552835717)) (node (lf 30239321546759) (lf 3244331) (lf 30239321546759) (lf 30239321546759)) (lf 12953542813) (lf 14967054551)) (node (node (lf 15944596496389) (lf 66528440295513) (lf 15944596496389) (lf 15944596496389)) (node (lf 129204361732267) (lf 3260747) (lf 129204361732267) (lf 129204361732267)) (lf 12953575601) (lf 8389353549))) (node (node (node (lf 4764803079) (lf 16443547813) (lf 4764803079) (lf 4764803079)) (node (lf 50031738724379) (lf 141304358904033) (lf 50031738724379) (lf 50031738724379)) (node (lf 132504104607889) (lf 3277173) (lf 132504104607889) (lf 132504104607889)) (lf 50033081278475)) (node (node (lf 2885902347) (lf 59930564993069) (lf 2885902347) (lf 2885902347)) (node (lf 106113677910169) (lf 3195157) (lf 106113677910169) (lf 106113677910169)) (lf 66524816023605) (lf 16175079629)) (node (node (lf 43433863553039) (lf 68727597867109) (lf 43433863553039) (lf 43433863553039)) (node (lf 127005875364007) (lf 3195187) (lf 127005875364007) (lf 127005875364007)) (lf 1135012671697354924) (lf 48934106505241)) (node (node (lf 117108257235077) (lf 1153058410315055288) (lf 117108257235077) (lf 117108257235077)) (node (lf 1351139264859291660) (lf 3195219) (lf 1351139264859291660) (lf 1351139264859291660)) (lf 46734143692805) (lf 1826911))) (node (node (node (lf 13355901063) (lf 16040911047) (lf 13355901063) (lf 13355901063)) (node (lf 1286173) (lf 9482770506746634698944) (lf 1286173) (lf 1286173)) (node (lf 3825639445) (lf 3195259) (lf 3825639445) (lf 3825639445)) (lf 7315497029)) (node (node (lf 15944059559947) (lf 62129856929839) (lf 15944059559947) (lf 15944059559947)) (node (lf 8264866511433774596240) (lf 3522841) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 136901614297241) (lf 1753300)) (node (node (lf 113809185431687) (lf 139104664330421) (lf 113809185431687) (lf 113809185431687)) (node (lf 10920724715757726105608) (lf 3473723) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 34638307647519) (lf 136904298930391)) (node (node (lf 87421443301511) (lf 140204578791611) (lf 87421443301511) (lf 87421443301511)) (node (lf 34637770743823) (lf 3342685) (lf 34637770743823) (lf 34637770743823)) (lf 1026932878649892996) (lf 69825364353055)))) (node (node (node (node (lf 1138823) (lf 141302345490649) (lf 1138823) (lf 1138823)) (node (lf 48929945329673) (lf 14093884496544902529118) (lf 48929945329673) (lf 48929945329673)) (node (lf 131403384971407) (lf 3457381) (lf 131403384971407) (lf 131403384971407)) (lf 963883583378350214)) (node (node (lf 79790579942186610048679940) (lf 62129453998121) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10551816850382935736334) (lf 3514795) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 7986421815) (lf 1245208) (lf 7986421815) (lf 7986421815)) (lf 12322920488879339946054)) (node (node (lf 112709673787531) (lf 132507192058031) (lf 112709673787531) (lf 112709673787531)) (node (lf 95119098552453) (lf 3326245) (lf 95119098552453) (lf 95119098552453)) (lf 8254873627) (lf 6376071255)) (node (node (lf 149534722342920) (lf 136905775440087) (lf 149534722342920) (lf 149534722342920)) (node (lf 25841543503883) (lf 3227975) (lf 25841543503883) (lf 25841543503883)) (lf 140200551833759) (lf 778331))) (node (node (node (lf 11074084997) (lf 7315726437) (lf 11074084997) (lf 11074084997)) (node (lf 101715631349897) (lf 9445881521099734106302) (lf 101715631349897) (lf 101715631349897)) (node (lf 106114751783057) (lf 3244397) (lf 106114751783057) (lf 106114751783057)) (lf 12101532535098123517960)) (node (node (lf 7379382255801213173892) (lf 16846282987) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 122608365592719) (lf 3326221) (lf 122608365592719) (lf 122608365592719)) (lf 16577388711) (lf 15101190349)) (node (node (lf 7527046280383705464964) (lf 1974385) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 56628540203047) (lf 3391789) (lf 56628540203047) (lf 56628540203047)) (lf 16980074653) (lf 14967038151)) (node (node (lf 46730922074117) (lf 13872496543863466164312) (lf 46730922074117) (lf 46730922074117)) (node (lf 129205167055019) (lf 3391821) (lf 129205167055019) (lf 129205167055019)) (lf 12953526449) (lf 8389402709))) (node (node (node (lf 2617434119) (lf 7449944167) (lf 2617434119) (lf 2617434119)) (node (lf 10404224882845128286218) (lf 141304224751841) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 8855301943827497320592) (lf 3211639) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 113813212455051)) (node (node (lf 9597722763) (lf 68727060930637) (lf 9597722763) (lf 9597722763)) (node (lf 123708011454623) (lf 3326229) (lf 123708011454623) (lf 123708011454623)) (lf 35737953443865) (lf 15101141137)) (node (node (lf 25840603750407) (lf 66528306044981) (lf 25840603750407) (lf 25840603750407)) (node (lf 1035927981531652230) (lf 3326259) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 35738356244527) (lf 53332287332377)) (node (node (lf 1237015) (lf 69827377979483) (lf 1237015) (lf 1237015)) (node (lf 97318390292621) (lf 3342675) (lf 97318390292621) (lf 97318390292621)) (lf 55531042021381) (lf 53332690001999))) (node (node (node (lf 13745036271623) (lf 15503777959) (lf 13745036271623) (lf 13745036271623)) (node (lf 1946329101) (lf 3187075) (lf 1946329101) (lf 1946329101)) (node (lf 7852171285) (lf 3309947) (lf 7852171285) (lf 7852171285)) (lf 12249124496039062568972)) (node (node (lf 42333143932939) (lf 69826572574799) (lf 42333143932939) (lf 42333143932939)) (node (lf 8265006124671490523280) (lf 3293467) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 101716973658265) (lf 7852466261)) (node (node (lf 96217938911371) (lf 1135041811574325428) (lf 96217938911371) (lf 96217938911371)) (node (lf 10920940896786378424328) (lf 3326271) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 96114251527134608856891438) (lf 136903762043033)) (node (node (lf 118207768879239) (lf 8389615733) (lf 118207768879239) (lf 118207768879239)) (node (lf 61026049777679) (lf 3318163) (lf 61026049777679) (lf 61026049777679)) (lf 47834058006599) (lf 140202833862871)))) (node (node (node (node (lf 1409359877) (lf 15101272225) (lf 1409359877) (lf 1409359877)) (node (lf 10330573011789929414664) (lf 14093884494345342271550) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 8781505959783715651750) (lf 3457383) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 48933166964805)) (node (node (lf 92919001325703) (lf 1925227) (lf 92919001325703) (lf 92919001325703)) (node (lf 10551960982613777367054) (lf 3383707) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 3691307031) (lf 1409068) (lf 3691307031) (lf 3691307031)) (lf 12322920488879339913230)) (node (node (lf 86321394720901) (lf 140203773485263) (lf 86321394720901) (lf 86321394720901)) (node (lf 125905424130181) (lf 3260711) (lf 125905424130181) (lf 125905424130181)) (lf 1532059) (lf 52232775720983)) (node (node (lf 10805715087) (lf 140204310323383) (lf 10805715087) (lf 10805715087)) (node (lf 58826892337163) (lf 3375433) (lf 58826892337163) (lf 58826892337163)) (lf 9371806279240076607646) (lf 6376087627))) (node (node (node (lf 13221601413) (lf 7852630117) (lf 13221601413) (lf 13221601413)) (node (lf 7969822190145161576596) (lf 9408965512754617893054) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 97318390276241) (lf 3375473) (lf 97318390276241) (lf 97318390276241)) (lf 14564270277)) (node (node (lf 1138699) (lf 16846250155) (lf 1138699) (lf 1138699)) (node (lf 8191210140627843104910) (lf 3326223) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 35737953558569) (lf 16174932169)) (node (node (lf 17043571204107) (lf 202317723713644) (lf 17043571204107) (lf 17043571204107)) (node (lf 10847144912193109417990) (lf 3522861) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 12953428125) (lf 14430036119)) (node (node (lf 10182981046451145187332) (lf 13872496543862660726840) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1053944579064422538) (lf 3539277) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 17248559281) (lf 8389402653))) (node (node (node (lf 9597689991) (lf 7986864231) (lf 9597689991) (lf 9597689991)) (node (lf 10404369013426501148682) (lf 141304224555201) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 483383) (lf 3342711) (lf 483383) (lf 483383)) (lf 128656686538890)) (node (node (lf 10403045515) (lf 68726792429613) (lf 10403045515) (lf 10403045515)) (node (lf 106113677893777) (lf 3277079) (lf 106113677893777) (lf 106113677893777)) (lf 94298575369917379513745432) (lf 1008919579920498832)) (node (node (lf 81604190059559036492267526) (lf 13724936101521842143284) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 57727112241189) (lf 3473719) (lf 57727112241189) (lf 57727112241189)) (lf 35738356211743) (lf 66526963769417)) (node (node (lf 47830433718279) (lf 69827243630683) (lf 47830433718279) (lf 47830433718279)) (node (lf 11879686309) (lf 3178841) (lf 11879686309) (lf 11879686309)) (lf 117111747322053) (lf 53332689936415))) (node (node (node (lf 40133852209159) (lf 62129454243881) (lf 40133852209159) (lf 40133852209159)) (node (lf 10537361557) (lf 3252619) (lf 10537361557) (lf 10537361557)) (node (lf 12416622741) (lf 3416479) (lf 12416622741) (lf 12416622741)) (lf 112713499443340)) (node (node (lf 42332338626565) (lf 69826438324271) (lf 42332338626565) (lf 42332338626565)) (node (lf 55528357437477) (lf 3490077) (lf 55528357437477) (lf 55528357437477)) (lf 136902151184553) (lf 696341)) (node (node (lf 113810124955783) (lf 69827109511223) (lf 113810124955783) (lf 113810124955783)) (node (lf 101716705222823) (lf 3440961) (lf 101716705222823) (lf 101716705222823)) (lf 140200686117051) (lf 136903762026697)) (node (node (lf 118209782210711) (lf 141304224768245) (lf 118209782210711) (lf 118209782210711)) (node (lf 11142328842320922066958) (lf 3473761) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 47833655336967) (lf 140202833862815)))) (node (node (node (node (lf 2483134469) (lf 876645) (lf 2483134469) (lf 2483134469)) (node (lf 10330573028832560971784) (lf 140204578889951) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 8781505959233624260750) (lf 3211625) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 57729259986953)) (node (node (lf 92918464454789) (lf 7315742763) (lf 92918464454789) (lf 92918464454789)) (node (lf 122606352326799) (lf 3260681) (lf 122606352326799) (lf 122606352326799)) (node (lf 12819308727) (lf 1671244) (lf 12819308727) (lf 12819308727)) (lf 13893197967)) (node (node (lf 112710479126669) (lf 140203773452463) (lf 112710479126669) (lf 112710479126669)) (node (lf 1368103) (lf 3424553) (lf 1368103) (lf 1368103)) (lf 12550758555) (lf 7986667591)) (node (node (lf 10805715081) (lf 1117028512710705334) (lf 10805715081) (lf 10805715081)) (node (lf 10994736881380184383498) (lf 3490121) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 175926223028280) (lf 8255135771))) (node (node (node (lf 1105927) (lf 7852564517) (lf 1105927) (lf 1105927)) (node (lf 1269787) (lf 141304359002305) (lf 1269787) (lf 1269787)) (node (lf 132503030833297) (lf 3482023) (lf 132503030833297) (lf 132503030833297)) (lf 50033081294923)) (node (node (lf 5033271307) (lf 62129722712141) (lf 5033271307) (lf 5033271307)) (node (lf 88521357631633) (lf 3457297) (lf 88521357631633) (lf 88521357631633)) (lf 66524279136297) (lf 16174932113)) (node (node (lf 25839664226311) (lf 16175194289) (lf 25839664226311) (lf 25839664226311)) (node (lf 100616656707719) (lf 3457327) (lf 100616656707719) (lf 100616656707719)) (lf 16980025517) (lf 53332287348809)) (node (node (lf 86321931657349) (lf 1153058410315284696) (lf 86321931657349) (lf 86321931657349)) (node (lf 59926403915789) (lf 3457359) (lf 59926403915789) (lf 59926403915789)) (lf 46734412161093) (lf 8389238813))) (node (node (node (lf 10134610055) (lf 7986798631) (lf 10134610055) (lf 10134610055)) (node (lf 102815008776331) (lf 141303419248833) (lf 102815008776331) (lf 102815008776331)) (node (lf 1532087) (lf 3473785) (lf 1532087) (lf 1532087)) (lf 42336231399437)) (node (node (lf 13624369291) (lf 110016824868412175078228012) (lf 13624369291) (lf 13624369291)) (node (lf 123705863905425) (lf 3408153) (lf 123705863905425) (lf 123705863905425)) (lf 106115288719513) (lf 745557)) (node (node (lf 96216999387275) (lf 136905641205973) (lf 96216999387275) (lf 96216999387275)) (node (lf 31338833158153) (lf 3309881) (lf 31338833158153) (lf 31338833158153)) (lf 69823350956063) (lf 103971162662587912732344344)) (node (node (lf 10256632915856673923078) (lf 13946306040904549089338) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1433647) (lf 3342681) (lf 1433647) (lf 1433647)) (lf 125908377247941) (lf 69825364451359))) (node (node (node (lf 40133315338245) (lf 66528037642341) (lf 40133315338245) (lf 40133315338245)) (node (lf 10537312397) (lf 3318163) (lf 10537312397) (lf 10537312397)) (node (lf 2007221) (lf 3359103) (lf 2007221) (lf 2007221)) (lf 43435743043599)) (node (node (lf 42333143932933) (lf 61029808201775) (lf 42333143932933) (lf 42333143932933)) (node (lf 29140078338053) (lf 3440927) (lf 29140078338053) (lf 29140078338053)) (lf 9150449853405433594024) (lf 14564368581)) (node (node (lf 7600842263877932630150) (lf 69826975162423) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 6789194545579406164104) (lf 3547567) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691307167) (lf 123709622395033)) (node (node (lf 963870386419851398) (lf 2089087) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 97318524510375) (lf 3162467) (lf 97318524510375) (lf 97318524510375)) (lf 56630151012359) (lf 140202699514015))))) (node (node (node (node (node (lf 141837671120900) (lf 6510338137) (lf 141837671120900) (lf 141837671120900)) (node (lf 48929945346057) (lf 69826975227967) (lf 48929945346057) (lf 48929945346057)) (node (lf 96218744414351) (lf 3342691) (lf 96218744414351) (lf 96218744414351)) (lf 113812943986823)) (node (node (lf 40133852274697) (lf 57731139051561) (lf 40133852274697) (lf 40133852274697)) (node (lf 52228882882575) (lf 3424517) (lf 52228882882575) (lf 52228882882575)) (node (lf 4228325431) (lf 3506559) (lf 4228325431) (lf 4228325431)) (lf 52232104501263)) (node (node (lf 81000834017453136196747268) (lf 132507192090799) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 10773348927599102173188) (lf 3195173) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 8254906427) (lf 16443416725)) (node (node (lf 1224988445433233416) (lf 140204444672231) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 828759099802157192) (lf 3342661) (lf 828759099802157192) (lf 828759099802157192)) (lf 140200551866527) (lf 9150593986187843240088))) (node (node (node (lf 78582687194285503361908741) (lf 1925351) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 119309428007063) (lf 140204310257855) (lf 119309428007063) (lf 119309428007063)) (node (lf 106114751783081) (lf 3391851) (lf 106114751783081) (lf 106114751783081)) (lf 12101460469257547055112)) (node (node (lf 110511187435657) (lf 8255266859) (lf 110511187435657) (lf 110511187435657)) (node (lf 105014031999119) (lf 3522827) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819292311) (lf 2064508) (lf 12819292311) (lf 12819292311)) (lf 16040714383)) (node (node (lf 112711552966797) (lf 9372026984762365821102) (lf 112711552966797) (lf 112711552966797)) (node (lf 56628540153895) (lf 3260715) (lf 56628540153895) (lf 56628540153895)) (lf 16980123835) (lf 14564384967)) (node (node (lf 29139004497941) (lf 66528440164409) (lf 29139004497941) (lf 29139004497941)) (node (lf 102815948431499) (lf 3293515) (lf 102815948431499) (lf 102815948431499)) (lf 12953575585) (lf 6107537437))) (node (node (node (lf 1543626759) (lf 15369543845) (lf 1543626759) (lf 1543626759)) (node (lf 32437673615371) (lf 141304358904001) (lf 32437673615371) (lf 32437673615371)) (node (lf 7084346957107568115856) (lf 3309941) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 12175328519691929477130)) (node (node (lf 5033385995) (lf 68727060930661) (lf 5033385995) (lf 5033385995)) (node (lf 123705863954585) (lf 3227925) (lf 123705863954585) (lf 123705863954585)) (lf 31339638497305) (lf 15101173905)) (node (node (lf 25840603750411) (lf 68727597867093) (lf 25840603750411) (lf 25840603750411)) (node (lf 127005338427527) (lf 3227955) (lf 127005338427527) (lf 127005338427527)) (lf 1135012671697354908) (lf 66526426882073)) (node (node (lf 117110136316053) (lf 1153058410180837560) (lf 117110136316053) (lf 117110136316053)) (node (lf 11068532857727317475340) (lf 3227987) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 55530236715013) (lf 53332690034767))) (node (node (node (lf 13356032135) (lf 16040911015) (lf 13356032135) (lf 13356032135)) (node (lf 15944730714125) (lf 9482770504547611443392) (lf 15944730714125) (lf 15944730714125)) (node (lf 7852204085) (lf 3219847) (lf 7852204085) (lf 7852204085)) (lf 5167947789)) (node (node (lf 24740152582155) (lf 69826572574823) (lf 24740152582155) (lf 24740152582155)) (node (lf 8265006124671624773784) (lf 3162395) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 106115288703145) (lf 1744981)) (node (node (lf 96217938927759) (lf 1135043461982748852) (lf 96217938927759) (lf 96217938927759)) (node (lf 10920940896786378440740) (lf 3211583) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 69823216672815) (lf 123709622509721)) (node (node (lf 100615985504407) (lf 138555311341754) (lf 100615985504407) (lf 100615985504407)) (node (lf 61027123585067) (lf 3211615) (lf 61027123585067) (lf 61027123585067)) (lf 1026937276696404100) (lf 105785658228184424664186910)))) (node (node (node (node (lf 9262121092) (lf 17248821471) (lf 9262121092) (lf 9262121092)) (node (lf 48932092846101) (lf 14093884496544902529086) (lf 48932092846101) (lf 48932092846101)) (node (lf 131404458746023) (lf 3506533) (lf 131404458746023) (lf 131404458746023)) (lf 1035945575462789254)) (node (node (lf 79791760605869319544422404) (lf 66527500509225) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 10551960965571011592206) (lf 3522821) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4228309031) (lf 1277980) (lf 4228309031) (lf 4228309031)) (lf 12322848423038629232654)) (node (node (lf 95118293049483) (lf 140203907735759) (lf 95118293049483) (lf 95118293049483)) (node (lf 125905692598437) (lf 3162407) (lf 125905692598437) (lf 125905692598437)) (lf 11585104751532957843482) (lf 5973401671)) (node (node (lf 149534722326536) (lf 136905775440055) (lf 149534722326536) (lf 149534722326536)) (node (lf 58827026571307) (lf 3260743) (lf 58827026571307) (lf 58827026571307)) (lf 140200551768223) (lf 745547))) (node (node (node (lf 13221568645) (lf 7852597349) (lf 13221568645) (lf 13221568645)) (node (lf 119307817394313) (lf 9445881521099733975230) (lf 119307817394313) (lf 119307817394313)) (node (lf 132504104607919) (lf 3260781) (lf 132504104607919) (lf 132504104607919)) (lf 13490512069)) (node (node (lf 7379454313395251101828) (lf 16040943819) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7010483411371519295630) (lf 3211535) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 16577388695) (lf 16174932173)) (node (node (lf 7527046286980976582794) (lf 1657386792662171752) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 56628003266567) (lf 3440941) (lf 56628003266567) (lf 56628003266567)) (lf 12953493677) (lf 16577716439)) (node (node (lf 46732801155093) (lf 13872496543863466164280) (lf 46732801155093) (lf 46732801155093)) (node (lf 129204361715851) (lf 3440973) (lf 129204361715851) (lf 129204361715851)) (lf 12953526433) (lf 6510256157))) (node (node (node (lf 4764917767) (lf 7986815079) (lf 4764917767) (lf 4764917767)) (node (lf 10404368998033204142090) (lf 141304224751809) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 8855301943827363070096) (lf 3252619) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 129206375243915)) (node (node (lf 10403029131) (lf 68727060930605) (lf 10403029131) (lf 10403029131)) (node (lf 88521223381137) (lf 3162391) (lf 88521223381137) (lf 88521223381137)) (lf 66524816023593) (lf 16174882961)) (node (node (lf 43432789794823) (lf 68727329300533) (lf 43432789794823) (lf 43432789794823)) (node (lf 1384489) (lf 3391797) (lf 1384489) (lf 1384489)) (lf 35738356244511) (lf 66526426865737)) (node (node (lf 17044108140551) (lf 69827377979451) (lf 17044108140551) (lf 17044108140551)) (node (lf 11611234469) (lf 3359063) (lf 11611234469) (lf 11611234469)) (lf 11953940565911115726917) (lf 69825498701911))) (node (node (node (lf 22541129293831) (lf 1108016365720617126) (lf 22541129293831) (lf 22541129293831)) (node (lf 1279038238836817932) (lf 3195139) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11363716797751741415444) (lf 3342715) (lf 11363716797751741415444) (lf 11363716797751741415444)) (lf 13758980293)) (node (node (lf 42334217674763) (lf 69826572574767) (lf 42334217674763) (lf 42334217674763)) (node (lf 1351717) (lf 3326235) (lf 1351717) (lf 1351717)) (lf 136901614280873) (lf 5973385237)) (node (node (lf 113810124955787) (lf 2023543) (lf 113810124955787) (lf 113810124955787)) (node (lf 97318121824421) (lf 3350935) (lf 97318121824421) (lf 97318121824421)) (lf 96114251522628260181950494) (lf 123709622493385)) (node (node (lf 118209782161559) (lf 8389615725) (lf 118209782161559) (lf 118209782161559)) (node (lf 61027123585039) (lf 3375457) (lf 61027123585039) (lf 61027123585039)) (lf 56630151028807) (lf 123710025162911)))) (node (node (node (node (lf 2483101701) (lf 17248821409) (lf 2483101701) (lf 2483101701)) (node (lf 10330573028832560988180) (lf 141304358953183) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 8781442908838841073806) (lf 3506535) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 40136939708425)) (node (node (lf 110511187370119) (lf 7449976939) (lf 110511187370119) (lf 110511187370119)) (node (lf 86441664369572064459407374) (lf 3424519) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 7986405415) (lf 1425454) (lf 7986405415) (lf 7986405415)) (lf 13893198023)) (node (node (lf 95117487743109) (lf 140203773485231) (lf 95117487743109) (lf 95117487743109)) (node (lf 810742502202318980) (lf 3309863) (lf 810742502202318980) (lf 810742502202318980)) (lf 2056379) (lf 6376054855)) (node (node (lf 11879456911) (lf 140204310192311) (lf 11879456911) (lf 11879456911)) (node (lf 32438747488267) (lf 3408201) (lf 32438747488267) (lf 32438747488267)) (lf 1581121) (lf 6376087579))) (node (node (node (lf 11074183301) (lf 7315693637) (lf 11074183301) (lf 11074183301)) (node (lf 7969822186296669536392) (lf 141304359002361) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 132503030833321) (lf 3408241) (lf 132503030833321) (lf 132503030833321)) (lf 14564270217)) (node (node (lf 1006739467) (lf 15772246187) (lf 1006739467) (lf 1006739467)) (node (lf 8191210140627843072142) (lf 3375377) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 35737953558553) (lf 13893181585)) (node (node (lf 25839664226315) (lf 202317723713640) (lf 25839664226315) (lf 25839664226315)) (node (lf 100617059377319) (lf 3359023) (lf 100617059377319) (lf 100617059377319)) (lf 16980123821) (lf 16577650839)) (node (node (lf 10182981059645553180693) (lf 13872496542763149099064) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 1417261) (lf 3359055) (lf 1417261) (lf 1417261)) (lf 17248559265) (lf 8389304397))) (node (node (node (lf 10134560903) (lf 7449927751) (lf 10134560903) (lf 10134560903)) (node (lf 87421711769739) (lf 141303956250849) (lf 87421711769739) (lf 87421711769739)) (node (lf 168229171806260) (lf 3375481) (lf 168229171806260) (lf 168229171806260)) (lf 1679437)) (node (node (lf 11476787339) (lf 59930162339885) (lf 11476787339) (lf 11476787339)) (node (lf 123705863938193) (lf 3293463) (lf 123705863938193) (lf 123705863938193)) (lf 94300641436780481776877592) (lf 1080977173958426768)) (node (node (lf 81605370651179753903570950) (lf 139104933028069) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 31338833174537) (lf 3178809) (lf 31338833174537) (lf 31338833174537)) (lf 69823350956087) (lf 53332287234073)) (node (node (lf 30238650327047) (lf 69827243630651) (lf 30238650327047) (lf 30238650327047)) (node (lf 11879686285) (lf 3211609) (lf 11879686285) (lf 11879686285)) (lf 125907840344261) (lf 69825498701855))) (node (node (node (lf 40134925950983) (lf 66527500755017) (lf 40134925950983) (lf 40134925950983)) (node (lf 10537361549) (lf 3260675) (lf 10537361549) (lf 10537361549)) (node (lf 16443187381) (lf 3441021) (lf 16443187381) (lf 16443187381)) (lf 1695823)) (node (node (lf 24740957921293) (lf 61030076637231) (lf 24740957921293) (lf 24740957921293)) (node (lf 29139809902597) (lf 3522845) (lf 29139809902597) (lf 29139809902597)) (lf 136902151184537) (lf 7852433477)) (node (node (lf 113811198697607) (lf 66528440279127) (lf 113811198697607) (lf 113811198697607)) (node (lf 97318121824393) (lf 3473729) (lf 97318121824393) (lf 97318121824393)) (lf 106115691372719) (lf 119311307448473)) (node (node (lf 118209782145159) (lf 17249050875) (lf 118209782145159) (lf 118209782145159)) (node (lf 11142328850567594852366) (lf 3490145) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 56629748359175) (lf 140202699579599)))) (node (node (node (node (lf 4630618117) (lf 876647) (lf 4630618117) (lf 4630618117)) (node (lf 84122774184073) (lf 140204578889919) (lf 84122774184073) (lf 84122774184073)) (node (lf 97318524526761) (lf 3260777) (lf 97318524526761) (lf 97318524526761)) (lf 57730333745221)) (node (node (lf 92919001325701) (lf 8255299691) (lf 92919001325701) (lf 92919001325701)) (node (lf 87421577519247) (lf 3293449) (lf 87421577519247) (lf 87421577519247)) (node (lf 12416639143) (lf 1687630) (lf 12416639143) (lf 12416639143)) (lf 16040714439)) (node (node (lf 112711552868493) (lf 131407143362735) (lf 112711552868493) (lf 112711552868493)) (node (lf 30239724216359) (lf 3457321) (lf 30239724216359) (lf 30239724216359)) (lf 16845856939) (lf 5839052823)) (node (node (lf 11879456905) (lf 1144050110474928310) (lf 11879456905) (lf 11879456905)) (node (lf 10994736881380318601226) (lf 3539273) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 21475369022) (lf 6510305357))) (node (node (node (lf 1006706695) (lf 6778560549) (lf 1006706695) (lf 1006706695)) (node (lf 17044376608779) (lf 141304358969585) (lf 17044376608779) (lf 17044376608779)) (node (lf 106114751733905) (lf 3506545) (lf 106114751733905) (lf 106114751733905)) (lf 58829174317131)) (node (node (lf 1812062219) (lf 62129722712109) (lf 1812062219) (lf 1812062219)) (node (lf 106113677910173) (lf 3490065) (lf 106113677910173) (lf 106113677910173)) (lf 66524279136281) (lf 15101173961)) (node (node (lf 43431850270727) (lf 17248952497) (lf 43431850270727) (lf 43431850270727)) (node (lf 127005875314855) (lf 3506479) (lf 127005875314855) (lf 127005875314855)) (lf 16980025501) (lf 66526963769431)) (node (node (lf 99516339658901) (lf 1153058410315284664) (lf 99516339658901) (lf 99516339658901)) (node (lf 1351104630041640972) (lf 3490127) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 55530505183301) (lf 12839492374438240485452))) (node (node (node (lf 11208351879) (lf 6912794663) (lf 11208351879) (lf 11208351879)) (node (lf 86871888846986) (lf 9482770506747171700960) (lf 86871888846986) (lf 86871888846986)) (node (lf 12483739828) (lf 3506553) (lf 12483739828) (lf 12483739828)) (lf 7315497035)) (node (node (lf 13624500363) (lf 1957999) (lf 13624500363) (lf 13624500363)) (node (lf 123708011454617) (lf 3424537) (lf 123708011454617) (lf 123708011454617)) (lf 136902151184567) (lf 745559)) (node (node (lf 113809185431691) (lf 136905641074869) (lf 113809185431691) (lf 113809185431691)) (node (lf 57728185999397) (lf 3326265) (lf 57728185999397) (lf 57728185999397)) (lf 34638576082975) (lf 103972048137830297584173080)) (node (node (lf 10256777044239291973655) (lf 140204713140459) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 34637770743847) (lf 3178845) (lf 34637770743847) (lf 34637770743847)) (lf 117111747289221) (lf 69825364418639))) (node (node (node (lf 22541666164741) (lf 62129454227529) (lf 22541666164741) (lf 22541666164741)) (node (lf 720662262378037388) (lf 3326211) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12148056213) (lf 3383707) (lf 12148056213) (lf 12148056213)) (lf 61029271330891)) (node (node (lf 42334217674757) (lf 69826438094895) (lf 42334217674757) (lf 42334217674757)) (node (lf 55528894341157) (lf 3473695) (lf 55528894341157) (lf 55528894341157)) (lf 9150418326558640242840) (lf 16443449557)) (node (node (lf 7600842271574514024582) (lf 69826975031351) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 828759099802173604) (lf 3178821) (lf 828759099802173604) (lf 828759099802173604)) (lf 140200686117039) (lf 136904298930329)) (node (node (lf 1253401) (lf 69827243729007) (lf 1253401) (lf 1253401)) (node (lf 97318524510351) (lf 3195235) (lf 97318524510351) (lf 97318524510351)) (lf 12027736550504854519879) (lf 1144037465621446862))))))
set_option maxRecDepth 524288 in
private def p700597 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xb5c13f4e0f8a22117a706c55d0b3d382e3ad86cd193534ce23885111a6538263688c8a9ab71fb451785171ab5381e5b88e0598fe2be2701ca95156d380662689829bbb094c6ee86e09bff12c46fecc93066e325a6fcc82f12a537b6688853f1bd937a619083f09bcb27044fc8a2c94e729cc0034ddb831a242e6b18598849b099c647824d193214e44854dc18aea15ec22f4da58c5a189c42886029b17001c1298ddb14e5242e65382671b16093464c8de5194202e400d8da4920b241448588289b4b323c15f8c9105a232343d687931bd2378c6e086e1000e1f44036813b1a5f36944044aef8a4a14c422f4ae795022bba175c1d1052a121c10d424d9bca06046c58ca104ce02e400d85971a5e07fc1758281049a2dd45bc8a89151a2b7c5fb86f50f2637a46f1824f1b821b840038ae7101201b45368ac31bf134be1338c8f1bca34bc653801b0dea1e4c0da8541158e325453a80fb1bf72f843e14df7989e2f1a697cd8b0b2e37940c08d2f03fe0bac1408ca104ce02e400d87ad0f2637a46f186e1049e370400381d515ce01b41268a6d16ea2b0c54481bb15be37da6fcc6db0e3606ec6fbc465043537d64888d09082937ce1e7837e9a5f099c6478d8b191a0aec648801b017237946508d2f16e22a5457c87ad0f2637a46f181b50dc2001c56187d102760764536829515ce14141294df18c4e37be5db8c7f1729378e3c986f514d6378c5394ded9316342a6f2c267191e32846c58c8b059e323416a8c99057a32446f28ca71a22121405c801b0dea1e4c6f48dc10dc21f444048bf7151a2de46f5c5a30b3e130c2828dc59b8a06ea6f4c7930dea2f0c5e38de394da29d45618ae91bc5379e68489110835379613380b900361eb43d8879302062aa45558a6d14ea2b9c5638de384a6114c0dd4de18e5a21ba6c4c9091b11377e6e082531bbb2f1c6edcc4f15d1376655481029baf24444a04dd59686115a367c6cf1935374e5648dd199b6001a580ca8d1601373e19b8ccd13860dfc254898f061e0f3c41489070829075e2aa81d7052937363708dcb9586318c5e14dc9861e21226e3c233094208ea697cd2f0b46167c36e824b08ca121c0da8dc588ae2b0c6e1cc63168535ee4868907105134be2d1859f08ca141469740ab8156324a5f3cc6717cd09362d1859f096e130c2828d7b049937063a0874d0dc136fe6b1859e9b7b168c6ddcd65127136e60e6821a9b6f2fdc5468db596f2168a6d9c9fd0ffd36c62cf8daf9ac606326d6cbfb1b57365c2ce4da98e6e1cbc1594da7937e1ca44e34da5831a368e5fa8da1987a2af26cfc18d1b3b168c6b1cd631579366e5fd8d998b3e365e5488b7a9b2b01cc190821b1b270dac6c8cae1163f30f458f4d2f84a634bc0d94d8f938a32926c6ca6d17861b826c5c1a301c6099c647823d04fd362648188289b0f26f46524d85938e32926c1ca9518fa284a6c0cc7f166d35fe04e800e9afb094c6bdc4571af32ba46278b469aef30f461d4d759aba2fca487cc9f121e328a6b9c53b0a52117a6b8c2b3056a05840fd4d6f846a08ec02b81fc947f28fc6524d6d96f235ae5fc8bf69ad332bc6b3c59f1acb30ec6b1cc3d16ed358610d8d5f96ea357662d8ade9ab71fb45178a33115a279a6accc4106d62c8e5488b229aaf26444e24d5389ba07bc6a94d5598fe31f26a9c7670469354661b8d4f98ea31ca6a6cc3b1a9730f45fa4d49945e32a26a3c7c50fa60ad40b48c9e9a8b1c943724d438136003a6a0c4b3099e34c41184d3f932213943b689c09a7b28445098855130534ee267859a9a73127411a4d3789a2166a69acb730b3534ce24e845e9a6302946494d2f95ce318c5614d2d911a24e2695c54b0aba32440b382b69a531d944e24d27894612745174d2588b6117427d4d0391be23b468184189a470b7411c4d159316345422f4d2192b2256c4ab86e508be33e43f689890b1628ca684c5851a11347e658865501be107268ec7ed1a3726245174d1392ae344c67c8989145934663f88d17924228c268ac471138d344e4ac86e49a2314fc296845e9a1f08c46464d0d92ae26fa680c91713be28b23b2c7651a01342e5158a3313c234262c5845e9a0f06940d48cdc9a0b17042de8cdd800e33743704d0382d6327a680c7710dc933fe0b1815d001d33f61cb814707ed33ee4dd838699f3245c48e882899ef000c00b83c9077e22fc1cf4cf5928a26da598cc3d166133ce61f89368aff15fc64b4cf198ea2eb2677c921083133b64db89b110e22612675c389078933a645f8ce7980a2082672c38b07ed338e41a883d079133860038a7d14f5337e40487d50f66327c3588c9c998f331c0038cdd9792336e6198a7699b328ac65444e789b6139c22f4cd78a9e167266ac907192d2bc663a8af099a7202457c8c7f17dd33464888ca8999f271c4e2895b131e117a666c4ef09c6117a665c889136d332644589b68ec71d8c3b786e4998f1e8c3d786e085970b2c6454cc58aa21672661c85509321c843708bc5179229c453c8c4d18062614470882099831bcc4aa4cbf82160e8c1ed4cbd8a9e1f2c12582910526011c0f04cbb91121d544d64cb9867e0c2c22f433b99260cec64b4cb78f8e1f343704cb58706324a659c8890eaa1892658c0d90ca91a7634e8674995f234449c4cad936e26b42468984995718b431280450c05) (ReplayFast.packedGroup 6 0x32f41fc4a7f800e2a0453f46c99916326405284cd192635fc05a820f04021194650826700361b2464e8eb319223afc760c6b1193d3ace7598c8a9d77189c31588310ba533be4108a81180d1b2664c8ca1191602941c186c9194613346498d7f016a082c107820108ca099c00d8eb319223afc64f826d19dd39862ac8e6099df322c6bf815f0152326c13381a301c6323c0cf819d04fe037406d8541192a234475d854b0aba15646548cef192d3aee2cf8b7116ea2ddc54a8a8915162be45cc8c3b052224d43e288df0cce3aec3544ebf8faa20245f78a9515f20a441478e77029e336a48dc91b19513af619b8d1094e329c45c54ebb8bd6189a72fc3730616397a75cc58908bd3ade22b882116923a2e6198c028d93133464980a9193635fc105820f0402119465086c9088632747598c910d7a067464f826d04ce006c0d180e3191e3a2c57c8a95172a1bd43cf86670376189c56185ed1b193ace2668c931afe39560d180e31d523a3a717c7750dc9040e724810287073a9c65080a51d6e09b464c8ca7041e119400d838319221eb43d081bb15862b1c5368a7516862f0c5558e770dc23ae472a43839932329c64784cd192612dc64584650966006c0d180e3057a09fc12c8e2f086a10a42a28c9708f20e0c3d6831d03762b0c5368eb3168602dc05d84570a9a3a441f84cbd997a2cda75cc7d119a53ade7538c99014a13346498c8b08ca35fc05a826d1d653ad62e9862c9d67006c0818eb1955629d45638eaf8dea06ea756ca8b173538be71783869d57163c3fe82b69d530af47154ea799423a963d88ca699b7001c66d8b489d1709fc06a80db0d7a327c3ea828f0522054c2a58cd11d07106464b4e2f857a09fc0d08e2b04b211e40b08e2f0a8939f6414830f07b5391625781fa9c57095c13f40a5993239f47418c8b191a38ac0524d699d4a24da052cc8b194235a46498e8b191a029423284b304ce006c0d180e3047608c4395826d191e39142428d109d4b26b442a8cac9c8b32440d18c8f04fe14b437282630dce02d47224ea391e224da750c0a508523a22516ca2d195135a62678ca5191a322c2598e8d1ad238ac2678ca5191a12cc0d1823b0eda1b9274fca7b17da30126b4cc8b08ca3a846b48e9e9d433234715c2cf1d1d35a664680a7193622342678ca508ca006c7158c9104da323c0d98541158632545368d69168639da715cc8d0966068c7154e9f991a322c00d8d43016a09b40d981031d3b2b1c6278aaa9d372a245cc862c9d331de44ac87089d07328c73e8c8b19323a0c7404e179c2e32a274bce4b16e13a363bc8959138d3a0e6518c8b04da3a0a668c55d0ab23342741ce8b1922323423284b31942006c0d18c8f03660b3c5618d110a8229b42428c9514d62b3c5a18bc301de001c741823b04621cac2558e8d1926110c1c24e83991a099c0538c9b0d7a327c37a86610faa053c2f88e830d1e3a5657f8e93987a2ef2748cb37152a2dc42cf4e8b991a12cc0d180e31d163a3e1368c8e9d1b32342678ca50ef21b92745c2c31cf609fa73ece7d19413a261618e8782ce0682742c6fd007539f61368e7c9d07076422b4e818d92327273fcc5b173139f664c8ca7191a322c23284b30036068c0718c8f03660b3c5618ac704fe29b453a8b4317862aac73d8c911cee167c5b88a9515f2395273dc515059e095c6a1823b046239e60f281e903ce003c372845f0dfa11e401d4e5584ce006c3d687b10f42040c72a86e09cef121c2a784569a37152c2ac855b1a36324273ac41f0836106419b83a108bd39ce0388e71827e0632737c54d0aa233466688c969cdb1abc64f4989931232a272cc7d31429370e486890710520c3c72c837e96af136422b8dc316ad39ae035818c9cd301c4315804b0319399e40d89009ccb35545b84dd39ba606e2723ce471585398e7028ab69c530aec7144e618b3e2de45468bf719bd381e2cf8e070519346e65487fb1a35397e22f85890825397641085d317fa318c5bf4e5b88ae2a045a64e5988120f6a72bc8df126d39563e880b70525394e377873f1c9d345e3ea8ca9192e345c64f4e518a02117a727cdcd037139365f78e4b98fe2eda724c0071552391e6318a6a9c8b06e45618a6d14d62b3c5a18bc3000e115c2a781d91c87381c2cf4cbd98fe2dc20ecc54f03b232f43704e418e36078238ac28d05261c540f041d98fa207641484e3f8b3e156464b4e3d895e271271dcd4d126938e65458c3b127138de4768936874b0e9464b4d438122350a71ace29191938ce47789349c6305840074d7f812635fa717c30d001d38b628583c09c571b94714c76d03d208d2713c3f9126a378e59b8c7f1869099e0d180e3047a099c647824d1bc60b6413f4e25911624c26adcdc1132e356a35dc6bb193d388e6b98c949c3f217c1994e178a2e14445164e13831a0fdc708cd81156d1ace3598c9a8d5b1ab464f46bf8d7e326a6f5c0871bb5378e70b8c911c26384464c82670172006c37a8de3000e01b409d8e1f0aaa37aa710c21b15c7317c5fc8ae29bd706346b18dea9c3f385c6488e110172006c1338de3000e04ec709806d1b62326270ec25318da386e5f68aec9c33050c0c64e17849a099c647823d0346038c160827e9c2b1b2c64d4e13849a099c647823d0346038c64682d304fd38461268267191e08f40d180e31916)) (q (ReplayFast.packedGroup 6 0x214c3154e8f91b20f2273cc31f0ace0fe273bc38b0ac20fda72ac1e30435390e1c683f69c83148c297845e9c5314cc293845f09ce29d2703cc03104137e62bc84df0b71336e60088208fe71fcc64f4b438bda1a52567c4e908bd2b1e2b98259056529d62bc85b88e2b0c7443746af846a00ac0e081c7015e003402a869b84c2117c2bc82ae84631f5c2ae829283b3025c050800e836729f456540a5993206cc66d8ca1014a0764651826d0416083c64e8465003608c40c68d2f15762a245cc86f50f1a06ec5618ac914da29e45e18b83196e1b8464f87170d3508c6268820b041e12dc232801b016e1bd40dd8ac3158e2b2c5368a7514fa2d0c5558be1188e115c0838231172e2e645428a8918e62dd45f98c390b3e2024283878d0f86233c4f98df912711aae30180071716319c5374231993a06ec5618ac914da29e45358bc317061aaa0ecc26d193206cc2688ca5099a324c0ec8cdb194202942598c8f1caa3254073820b041e3a720d9ccdb19320294118826d19221194133801b03662b0c5368acf168639dc7148715000a390c35747159c52119400d81b3158629b45a18e7714d6099c38a8e07000d38a605b81830e2908c664681d90966068c07182308d5f0a34149848b1c811066044818c84633a3c15d86b104fe08ec11882591cf1076666d8ca119320294232826700d60764100820f08323244357818d1a5e2adc3e887cb152a2be41468e770dea2d365a686e115022f32357c465003602dc09d800714d629b45548ac30d5e09b408346af803603dc7574419993232840528cdb03b209b420c46ab800e38a40258c9f0d373aec3558c9a883332842668c93041e12dc2328419192a323c035801b0d3602dc69786f50f1a06ec5618a6d16862f0c22b8cb70dc2327c3e78ca91b62152c2a68c9702f2248429d8e748d37006c75881068c972d2422b441981ce0edc65086af19461334649820f096e07fc0358c9d0302119400d80e30dea06ec5618a6d14d62d0c5e1800708ae00f47148501193e1aac056800b005e1a7433a869b0c960ecc7648db10a96153420c8c969d9304f47648c9717322a245ba859f0a96106620c837708393b2e003815914de319c5574ec980d6327402586ab193618ac43f86270df23b162e98dcb83763b145c146af841e01ac64e846500363b2407280b70d5e327c6e58d2e9d9309b47644dc3886e370a6ebc42b1bad3b26107806b1d3b3274232801b0dea06ec5618a6d14d62f0c0038e6d1c5332dc09f8d2e83b301ac64c8c8d1c5232440ec8c93012a027c00780b51d391c562328ec90e290766035846504ce006c25a81d91d96001407280b7036606346978ac3156e1f445368a95159e2d0c57c81e11cee0a32765c06b1d3b119474e8ec988ca006c07b81b3158629b45358b43000e39dc09d8db09d3b09b438ac01b020e3a740d941d9896a1194133801b0dde06e45618a6d14d62b3c5a18bc31cee115c38a800702763b240ec4715800a02dc38a8ec99cc60632714cc8d0346038c7148095013e003c3588e8e9cfb10dc1d18907121a39f2714cc8d193212cc0d18c93099e32947148c9507063a3a763c6ab193d3b1653c8ac89d7b2ddc2cf4ea7827e17c40c686271d4b39fc55d4e29991a1194259801b0346038c07b80e7191e06cc15d86b11c522b0c13f8a6d04b229ac37280070ef200f411a800f03ce00bc22f8e8788fa1c22730c0fb1b8b323c6e28c94946728cc6544e55886e0e141c3830b061e35cc25689c5137e1bfc2a0896c9c0f01047034cdb814a03ec64a80f919b6323a6e2c5411d49336e2a08ea69207336c22b46c98a82329a358c2bb1c550e0e15d8e291ae61b940f38779046902963648383193202946458ca11206328c6e28c9d0d62324472a8ec08d63133464984d1194a12dc1368c8b01c6323c15e86b1192e30ee2148e868d63322c64e8c8f0d62327c2a08c951a221194259801b11e2398461d854d0ab6115c6548b43131629b456181bb0dce1b9468d89f9137d398605b8151020530ee2cf8b7116ee2a545458b3718760fdc717c3bb1269371664c8ca1191602941c186c91206328c2668c9309a232941078201096e07fc0718dc51922395464f8e2f192a10d475e826505ce0684730816b192d3af664a8541191d391e6e681ba9c5f32442328267003604040778e2f0852325c2ac859f16e22a5457c828d029a1bd40038e47037538be64884b304ce38bc64b8101191e3af41c24e2f89661564468859f16e22dcc5bb8387152a2a1454582ef15f22cb461d83c1051a0fa449a4dc59942328c232801b1b8a327c71784350852325464b810111a223c449a8c3b15162fd44048dcb8dea32dc6e581ba9c5f32846518dc50cae12cc7178e8e9c63056c7184e2f8da634441c284ad138a1da47174dc588ca006c071826d1b893afe48c8c969b8b05a464782bd034210d42148d11192a325c4688ebf11be24d461d8a8b16ee167c2a686f51b893afe762859f0a96156c65487fd1d7d3b165bb8b7915162a3461d8bf7126a202447787c51952163475fc98b1465240e65086bd193e240c6488e558faa083c100846504ce006c75f8809016e2fec1478b0395222c0a481c4cd192612cc2218387070a038c72a8e8f063a110c15e81a10266059c0b08d11192e003c19f83151052250448188df1952156c761c59f1d67) (ReplayFast.packedGroup 6 0x79c69c82b6854b1b1464e86b9193e1b2c64d80b112ce0754373806b0a82329c4838c8d0ee60b4c0e08c731dba1c2440c8ee10546324c2dd802f0f8a0a943fa8d730a6a08d42f28ca9093e326425984e510563294793888f192e109420d841311be0e247454907920e14d464c490783aa3cc42a08ca71e720de6035896701621ae436581ff0da202cc1bc837b1e760f7421b834f0d8a327464f8c9b03aa1b9c6b9853b090a138c24e84a11bce329473a84131952237c483890d071220a441588490b7600bc007803d16321f942ae8f1896331d6c64882c1056e1f1458c821b17363ba477d85ed152a3cf65ca86269e771ae464f86d119163cdc64b4f3983aa02c436886cb03fe02cc6458f31086e1ae464f806b1ae63cdc64b83371be6370c20b4f37828a367a79ac5591e67242c70c4f318a6a326479484d10eca3292797c0a30132003a306c05b0c193cb622c845d093a39d41da4eff882e325a774c2810f4a3c825cdcee917362ef461486270bda19f40f18eff15a2319c5ff4b1995b62b8454a8a8b176e304c6128efb17362c642f686269e57370c64b4f29896613446c24f2394ba295c64c84d11949107620e8c969d173cac7948a95176e30947918b7515122e6431686290e8619f47454f2b8dce3bec54a8f2996e23c8a77dcbb70d2a17bc2f68efa9e4f156c47f8f1910561b142f24f258c761a4a783c7630ee602ca058c96703aa0154007802f00561c243b187730da202c277ec31d12de12c2058c055001e00a401680b1086e204c35c817d1ddf0f6c20689409dc309fc29482629c7b0a5414981cf1b1531ce16981c104fd259e6b986d112ce1b2c517c00d001602b427080ae92cf1b1436886cb001a002c0ea80ad015e1dcc16981c1046a10dc38484ab0bca0c3c1bf41d58dfe1c1c77781d505a609fc6b986cb0da21ae43628c9f193a259c2728a571c7a08d24b3cc9b0a6a32642a08ca70a5235cc16987070dfe250c373806b194a259c412882b108a279c78382631dc2079c11a84a3093a1384649888f1dfa28bc6548f2316e62dd45428a8918e631643d289af0dc225c45e48a79180620844e588c113e528be3fa8a45145d3c8e77085a29e0f002c00680db015e10dc1ed4e0794f2381a0eac6ff03aa25746b985290a6a326452b806b0d961b4435c80b31916327c21b8ccd138a262c4c78ca9105225044838c97028a156c6d84a7d9cc60a4a0eac1d5086e10f453dc6cb016702cc00480b083ab32946468eef0e0e250c373806b08fa35cc2a0852912ce12146538535104a20ac42283db19320e242688a7d0012002c00883b50d961b4435c86c51936322c0588c9f193a1d6c1a783371be63c1c2508a7b128239d45228817026605ec654827f050208f40ea8a9515b63c8c10d87a50be217b4790c1e31da71b845688cef98ce2f120eac75b19de2a8c5db81d51da63b5c77d8f21179229e453b800701d2032a77dced70d261e944798ed499df17bc6774ed38fbe17b434a868f19de23cc3208e9f90423a7c00341d5979e2edc3ad85f119de3b4c76b87df12e607543914ed38d1e1a4479088f31da533be4b888771df626c253dc6d119161b2c64d875b0d8a327435c8c9f07ba0e2437f88df127610344888ca914f617c409f8f23152a2edc34a87c50fca33bc40c4f23956e2e540c38df18cce189a53ec6d114f933be1608c90980b05142ad8dda94fb322c6528c8d1dde01ac36586b90d8a326c05680b3193e3274006803d00ae016402a834f08fa35cc2a085290a6a259c2428ca719322094415884506fe0f6c7838389076a39d41ee8de711be32a453dc4d10eb6250c3738cef01ea03a40038a7714f629e453e8bc9180a199c6f8863d0c7e1b8441088771df937c679087a50dc217b46f8868c9e431f643ef86e099df13443ad89430dce3c7464882c1056e1f147878f1919de2a545db8c13184a2c642f689730d1a26c462e8a8b17363c7e32c86269e3b050c3f28f0e9e0b29745228c99195213442ad8f089e071d6c441862c9ddf3c0c014811b1dde3c1278dc48106313bbe7778029021e003c02c83d9086e0dfa4b3c47d0a82259a777c11b00d63bba58cce8b0cfa18f476b86e112e221dc4308bcd06622a065408b189d171e9477f8e8b0dc133be3ad8adb18ae31c410d89b7136221dc4b98a0113e6078c4608cef15b13c667898f1798fa2a545b8859c9e2b115c0f18b4518ce2b42789ca13142a272c4e68f1192e625c476a4f0f830e2adc54a8bb70d2a1a4c2f78f0d8bda3b5a785c3a108253c26485818e9e0f12746b94f058d9602ca781c10f02361c1c37f806b05a63b94777c5351dde3262780c55905253bfe34685ef1042272c46088aa9dfb17b43a189b71df718ac77ccead18b93bde3498e038312380c5db4ef5989e2c92779c42519453bc619a84571622319c5a24eef81c6322c776c4b31dd736740c74ee995163b9e5bb85a29dcb08d411d80571dc700a40074ee18966133c2688edf9926323411d8edd812a027c0074edb93fa324436886b91916327c40187e50286206452e8a57193232942ae818b156e2af454a8a8b15f22ddc14a85a1039a12cc2688ed9846a323276bc63d0c7e3b563708ed390423a2e7458bc8937b295c4de4ed180e201f40034ecf859a16e2766c7f514613b2647889329d6328c46544eaf9c3215744854e9d90be))) (q (q (ReplayFast.packedGroup 6 0x8d63628234855b20447204235993a08d437e86ff0162323c156840b0b1237246c4440b8816162621b8940881722b478242358162323c15686cb193610dc37386e300d61b4435c86c51916327c64e80f9081620643e282351922200c0a18eb9128108d605886c5046a16224e2c55b1425162664e8c8f0b12117c29e8f048b1314ac7824235881620643fa8ca90162323c15686d119161f143628c9d01f21ae464f86cb19360d3c373806b090a08d42a58589192e051447f81871e1e3bdc55b881b0c7a2a5459b8bb707f21a542f885ed06661b846778b10846b0ab421b840b1022326422e88190fea02c464786d119161b1464e80f90d72327c365806b046a0dec27084a1145e2e641308ee9055e3bbc64b4235855a10dc20588111932117422c88190fea02c464786d119161b1464e80f90d72327c365806b0a8e08d45cc89411dd23caa11ac40b10321fd4156843703ce08d438388ad1281204626d8a74901b15e4720440b855a10dc4a088110d8a32740588c8f0da2322c07c86b9193e0ab43658c9b086e1b9c03588df138a20ac187880d192e375c6548f1d19220b1c5428b991dde0f6c73e840b074211c4130845f09420ae25ccc0291c7e04aa542c4371b860dfc01480590159203615689c5061e209441188df0d8a32740588c8f0da2322c07c86b9193e1b2c64d843700d60f740a2892b030e27f455b8a95166e203411682c705be0dfc6488c99063a15641fc480d991e322c07c8145030e2aec5448b9915be2ae45428bad156e2a545db8aa30dce20ac7878805191a203464c82e305022f9c34887950fce1d1438d821b1e5213444aec95d19492f9e2f68a798f1a1f9e37087e717ce2f12406c82b0dce0b3464887e10fb61b845e48a7918062034652875b1dea3b5c41086910be23bec33688c10a6e329a77dca6d1a0a0e640654ef58bde21dc315480d89ea20324e2c8df0d8a32740588c8f0da2322c07c86b9193e0ab43658c9b076e1b9c371806b1b1232a46bd8c97028a061c55b8a9515f22cdc5db89c5104e225477a8c8d1dd23bec64c899b09ea271c4ac8f058f7a329a77ac1451dba0b1c16f80b5192232642b587e51e021a54121824107ee17b4370839d1dea2f1a4e2c06b01f205140c38abb15122e6455b8a9518fa32a446f86e71052218c77d8c8d045a0b1c16f89c519223264652856b1e3a1f9444185bf1d5e28544d3862c9df703e40a2818715762a245cc8ca911be1b9c7748c99059a324478e85bf1e06329427a89c49dd332a4770c1450ab63b6e6df81869d0f13447844e3f801a02b2156c6cb055a1b440594bc38dc22f2461981cf14ee001a545c6951bde18aa536c243047e3412535c6931e1a1a52357cedb0d3716e42978dc0884b17b466e42ad94d61dcc3688c8b0162323c3628c9d01f21ae464f88190f8a07fc64d8c93100a1b9c0358e3f19221fd465482ad1932063c55b8abb152a2a245db8b990d36109464b814511fe1a543498f0f0bda18f42df88870dc218b45e18a6d17aa1d7c2678c048d37322c0358c8f01f232640c78abd15162ddc34d8e871dc2087c28a86ae9dc30754772823503ca02bc016851307b53a1e645806b191e03e40c78abd15162ddc0ea82610d5e079c0f2821f08be02bc0178e868d5f324c11a87070056271c0578ca500aa133c157854b0b411a6e64c84e98966168a156c1d50ee610ec77082ad055615cc34d84e90d5d3b867678edb89ba390271fcc8b01f21b8c64f87c519361b9c03582810286200c0c38abd15162ddc75c8e3f193210ec4a04eb991be36244158f0e9d1712cc6ed4a6b80d61ae464f86d1191629ac36580b3058e0b7c6488c990286063455e8a8b16ee38fe4a084251c7d35ce2ac859e9a7301540bd4b9b899e168a53dc5ed0e2618aa535c6d114d6326416f8a7a94d71b4435c8a6b19220b1c53d48ad93f614ac45689e894d7322c64f806b028633446d84967899e376a406c95d138d106e20d8c96882f29ac00342a59b7e063a0eac00b001a02ba058c6b9054a09dc5cd80b10da2322c15281d5101a259c014800f00ae038c035841705820abc2a5827d0a6a1c2464c8773191a3cc47844c73992e160c75c4417854a324413e80b10da2322c64f814317360a940ea880d12ce00a4007805901c601ac38487731e0e323421b8f31030e2af45458b7707a614d464c8f350b3a325c66884169737327c3658c9b101a0a940938c9d0052038c3688c8b0dce01ac37e85e510560f5c4a088df173632440a1827b10321f147874b9b901a0a9409380290d96179405886fd07ae2504412882312ce003c02b82c110321fd44958277055e16246b94b1989ca13c422f480d8d962034483c6b9193d203605886d119160a9413e827704f629146548a5d1932259c014800f00ae038c0ea806b120e1c243b9880d191a0ac47918c910aba050c2ce8d63030d241e05886d119160a941eb83d907a635cc52b8ca512ce00a4007805901c601ac4838c931dba0dfc646849d08263c1464b4907854a00a437e827d04ee09ec6b98a451952259c007805701c602c436886e3069e02cc11a849d055e3b6a40bc1890a832a4456043798b12325a152c2a5148a32a45288ca714ba326449f880f1276205c40986b9193e1b2c05886d11916259c0358d730a8232340598f2306f2301464b83371be6105a2a0c1c11dc2) (ReplayFast.packedGroup 6 0x15de64c8577192d0aae1558c9085370a6c64842a7854e32422d3c5a7193116461ee859713fa16422c7cca91922163c64b437986f232422c3cca90b0e32422c1cc910b06325a2c0cc9919221604654457f993215fc654457d993232442be8c968af332642bc8c908ae732642b98c9085c709942cb81ff03020a0417146a98d52327a35dcca10d76322a2f0c5e11939175e64e85d7193517762ee8c9c8c5f18bc64d45d5993a175464d45df8bbe3272339c6731939176664e85d91935176e2ed8c9a8bc7195c30985e294bf27ac4d0880513fa24b452f4a67934224b440289fd0b2e299a681cc8b1a06325a1c3c387192527064e08ca4847708ec6464237846e323211cc2391919348e6468ca11a46322a2dcc5b91931270e4e18ca4937f26fc65246398c72326a667cca5199e329a36bc677125a184c32b81810dad1b4e40286770cae24b430986d28db320140c08677125a184c36c46d5900a060432b86130cee1b521edc3db1929026664d8099192502a664d8c8b0152324a0ccc1991915064e0c98c8a86f70dec64940a1993602846464225844a3232117c22f1919029e64d8c8b014e323204dcc8b01363232051cc9b0146324a04fcc93013e3232055c0ab19350276649809d1915024e64580931925067e0cf8c8a81670d3c0ff81810c2602ca056c18103fe184c056444b87ba24b40c0834f076e112a224c34f0b2e0f741db892d08910c661a783188ce319c464e46518ca2327a327c64f19391a5e34b8c9e9a3f19dc68f8c968cab19dc32a46538cee195c329464d993a193464f466f8cde3272057c1810c260d3c05741f983fe0a040fc412984ca0edc0c08128825b0edc32b8181025905ee33b8181050205ea0bec3dd0cee06040be41a18342322a15ac2b519210ae615c8c90856f0adc64845e98cae17a20e5c265039507260ff81c88bcf184c2f3476999361da465241f383e632420fac1f5192107a664881e919190f361e68c9487af0f5c64a45359932325429a8c8e8a77323c29d8c948d93323c3648c948a6f329c64c853719290f2e1e58c94824332540908c8e8237046c647411f993a322c08f8c9487a70f4c64a4435992a324c21a8c8a883f325c64a841f192510ee64a8c990876328a21ccc99191610e464a4421992a32642108c96824b32540928c9c822f322c08b8c94884732546458423192d200e33b89fd0502200a0bfc3dd0cee0a040bf444d87ba24b42cb8181076e1132223c3dd0b2e0d3c0c083b7088d048e64e8123191d3b0664e8ec119151ab664e86ad1941044e64e81131929043664e810d1915046664e811919151b0e64d8c8b0d863272363cc9d19421b1c64546c19946326c3608c9c8d8b327465186c519413a066518e8119151d96652876519411fde65487f7193d1fae64f87eb19411fb665487ed19411fee65487fb19211a6634c8c9e9017202c6504801900a0a0433b88009b67201433b8db28ff332443fc8c9e8ffb327c65487fd19210a7614e8c9085530aa464847f5994232a43fa8c908fe732843f98c908fdf32443f78ca0997f325c6458cbf192925064a08ca28a8b165c4f583b70a8929964f588050b2e24b44fe8a6494c327ac4d0859713fa24b45304a6393d627f42cb88051342298a217cc97193210bc6514427884e3262216cc99191610b464b42cd993232441668ca0948732946548a431931296e64c8ca514b63282220cc991946110464944459946322c2228c9885c3322c65082e11931246648c891f10511ffe3ff82b68237322c08d8c94938f28dc4ad89c69ee3273c22b4f6f936a3db65f98a3198b63162515ca31095228aa7b5c7d710113da62968d11199a262c4e04f67831e062c0428145084f324c2138c969ecb1dcc3b386e48efb1df46464f63946227846668d21138d3d86043818e9ebf277c48a8a309ebb11a40dc4f5b8ef61dfc64d808719193796293853308be262c6f24f598286062a7abc1451ced380e70186949eab13ac26f845e99df25cc4b886010dc233bc5c5433783ce0cdc27084b09ea713b40df823a9ea3251c4a28f10951b2afc1b58a8d16413d3e4a381a90ea62b8e10e8ae3136d3d3619183211d3d2a465488b409e9715747a4c1430fca0a52119c23319193d1e49b8f4583163d0e61f8f4197f22afa79fcf39135e26b4265875316993cee4e789cd1e73251c4a48b4c9dc7033477142af83f6018c1574b4d969a115a798c759101107ee15782b50e6207ea57cc1410ad6384a54ac1410fae34ba544c3a10ae21052126cbef17e62a545448af915be0a3c12682149e570cdc22c8e75082a3ca602a80d7001d3c9e03583849e330e141bf802d06353c2e0428f078eb234ba782c3c507920e2c1c782f105ea3ada567c4dd159d3bee2a585591ddf0abc6484ee9805204aa75cc16d04ba160c15a4de7992e379c6544e3f9e16325a34dc69b0a46139a406c80d0b712b965488ae49b93137c7204d7994ae271a625c241047e240a5e1c1d31785300e6318c4a97cf2f2437042b1856232425d6c1cd05670acc6484b9d8ab205046d840ab815632325ccc1d30e8e086a59bc0d9001d2a1607c8eea94eb2dec3168a91173d28be4a18708915b15040c746d1801638fa365cb750b4508d64e589cd1da902c60588c8f046a294465386c50f7a327235cca8d1739162622b8d7904a9102e0a987e50d25)) (q (ReplayFast.packedGroup 6 0x324c27a8c988ceb19d464e41eb83d63232305c60b193507b60f68c8c812f326c04b8c8c812b323404a8c92812332340488c8a84b7096c647425d84ba324212bcc8f04ae32420aecc9702ba322a34ecc9f0d3a32720b1cc9702c6322a0b2cc9f02ca322a0afcc9f02be322a353c6a7193d05de64f8177192d05c664b8171193d056e645815b192105b664b816d192105ce64b8173192105866458161192105d664f8175192105be648816f193d0a6614c8c9082cf324464b8167191525666528959194d1dde64d877719191de6652877919191dce64687731941150e1328597076e150a3f8cca119521fc464f46079936181c64f416b993e325c0b58c8a921f243c6544913993e328c4898c9682f3327c64b8179192105a664f8c8b02d23242488cca9192e24446514197832e322a214cc97192610a4645443d992a322c21e8ca28867325464c84331925268664a8ef3192d10ae64b8ca30856324a221cca31926110c6454431992e328c2188c8a887f3264645843f192510de64a8ca3086e324a2dac5b5193116ce2d98c9890332064650422b845632323becc9b0efa3282318c631193518d631a8c9a8ed732343b58c9a8edb32343b68ca48ecf32843b38c8c8ec7326c3b18ca08c6f18dc64d477f994a32843bf8c8c8eeb32943ba8c9a8ee332843b88ca48edf32843b78c9a8ef7326c650877b19491e1640281ff0c261e123c5c8050c2626840ff878a8f0f07fc40289a10f0d1e0e402861313421e0a093cc8f193a049c64a411d991e327408e8c8a8323064464543d187a2325213ec27d191d0f661ec8c9484ef09dc647410f992a043c647410b992a042c645419b8336322a139c273191d045664781151915042664781091915044664e8111191d1a863508c9e927b24f465146b79936322c35b8c9e8d6732843598c9e8c6718cc64d46a38d46327a352c6a5193d385664e8ec719351afe64e86bf19411b366508c9b0d9a322a704cca11c2a328a66fccdf19151ad66518c9b0d6a327a67fcca31cda3272483cca3120e3282534cca31c123282367cca30d9e322a35ecca319161af464f493f927e328a15fcc9919220afc64742c99922322c1648c98858b326464882c519190b1e6488c8d058e3282161cc9119160b0c64642c19922323c1608ca0857b323c64882bd19150aee6478c910576323216ccc8f19320b6465042d1991e32341688c9885ab323c64582d519310b6e6458c8d05b6326216fcc8d19320b7c65042cb99420b2c6484815902a3282114c229191909c61388c8e845b08b4646427b84f6323a13cc279191d0b4e6478c8d05a63282167cc8f191a0b3c64542dd9942323416e8c8a85af328464782d7191506560ca8c8a833b06746454a19943232a250bca17195116a62d48c9893ef27dc653480f901e3282409c813194124ee49d8ca28b6316c464c4a3f994628fc6544a41994a32845208ca8949b32946538a4d194128ee6548ca11476329a52ccca51946296464c4a579946329452b8ca09497328c6528a4b194d28de6548ca5146e329a527cca5194e293c64c4a3d993232a451e8ca69473328c6548a39194d294e6518ca714a63262523cca31952291c64c4a45994632a45228ca094a3328c6508a51194d295664c8ca714aa32822dbc5b71931297664c8ca114ba328a524cc9919422924654499b934227f44cd47899342184c0ff8788925b26844f5892d0b2e20145344317869e0edc18b431b876e0c6a098c3b704ca060432b81308257099432b81810255267e64b8cff1915113e1db834f030224b42cb844e825f09941db8657030204ba174c265100a0a040c0859705d10b96132880503fe0a040c082e485db0994402818103fe165c17649238cee24b44fe8922924b27f44cf460f8c26183a308c6770c210f761ee892d0cee2492494c3dd0cee27f4496892899f332a467c8c9692db27ac4b645e58cae184c2f2496b934225aa20ac415192d34566528d151951279e4f589e6996319dc658492b87ba19dc4fe892a924f0f7433b89fd125a249a4f4c9fd13d128d651a8ca89a3b32946548d1d194134666548c97193e3464650426184ca09822a3c9eb04ca165c2a3425f8502099412f42e7900a09940ff859705020b9a685cca71952342c64b4d01992e329c6808ca884ff09fc64743ad875a325a1d9c3b707650e961d28c94881b103464b43ff87fe325a1d4c3a919290e8e64a83a3192d0eae1d58c96875f0ebc64b43a7874e32521d8c3dd076e0ec21dac3dd076927ee4fd8ca68823104464b440f881e325a203c407192d10262048c96880b101464b437186e2324a1b9c37319250ff61fe8c968673325c19c8c9286970d3c1a5436f86de324a201c403192d0d1e1a38c969973324c65c8c9486830d0464944018802325a1a6c3dd06990d161a28c96867f0cfc649433d867a324a1a1c343192d0d261ee834f06910dde1bb8c9286eb0dd4649459587ba0a044fe8594933b26844ce41fd850207f22a4c26513d60edc2a44d099952342464b44fb83fe165c1a784fa92d327ac4d0896889ff26841a781ff09fd13f64d0834f0b2e13f2295cca70a563252291cc950a4632621d0cc9707423252293cca70a4e32622bdcc990af632a22d5c5ab193116962d28c988b0b32a42c28c968b27165c4fe82810b2515d664c8575195115c664b85711931) (q (ReplayFast.packedGroup 6 0x3a4e2c8ff13893da623c83869ecf219c4a04f6596fa2dec2d14f638fa6156c7aa4f5f89da3d6e0df8d0e9eab36b44044f5395220fe2797cd8912813cae22c8f2b1a213cb612b82b49e5729a43d98e809e4f286c4fd4f23943e27ea78dc38108e60e1223ac47508fe0dfa78cc7c514653bce3688386980320846168c4f18013ba64b88a14982b30f460a8860976330f45d84c5998b2316c6414ee5822e35fc0078edd86720e02767c97114193b360718101057a0682654c5510aae157478a4b4598ce2d1422b4ca786220e1a652c339001d32865bc8c9f9ad6202264bc9e913f5324e2688f311eda26da648ca391bad27f623c837e92331da43ba86e4900b120c38381c88fff327c48c8c968cef27f433b88050ffe32424e3cca5194e271c6544a2b945632a2647cca5194e323c6548f69192532667b38c98991b32347b28ca09c5332a464b8c93194e32847b18ca49bf3327c6538f5f195137966528f5b194137266538ca9194a379464c4d7b994a3d5464c4337991a324c64b83371921328e6478c8d1ea6324a1a7c34f1e35325664c8c951b923292058cca3192a02c4650424d900a09326bccca31e46328264dcca31af6325a58ccc8d16323292563cca3194a35e46504905994a32446fc8c988da3326c7978c928caf32646498ca71c523242309cc8f19322b1c6484265993e2414651418184ca060432b8ee88c1b19dc309860c83ff07fc0c086130da136266548d89194526f66508ca3137a3292763cee5191907ee0ff81fb19210abe0ff82af192131ce6398c909513325c64c8a89192938fe71f8c949d7f324c64b8f2b1929390664c8e4119293ae67938c928d3732646548c930d363252156cc95193232441568c929d5732547968c929d5332446508ecd195139ee64b8eb91921203664a8c99101a3242408cc991922204464941d99936076464643b7876e3c646494d5b993232847678c90959f32345678c989a73323476e8c928d5f325464c8ca90d5e32320eac34f0c2606040ea428183020a0433b8d38991732346488c8b1cf6323a4f5cca913d632646ad8ca09cfb325464b8ca31cfa324a6e1cc95192e328c6e18c929d3332946468e99194d39d664a8c971cea324a668ccd119453a8664f8ca9192e3aac6484d7f991635fc6494d439916350c6464383991e323464a8c9107063292715cc911c56323a358cc8f191a1ac46484e6f9922323c7548c8a8b2f39bc65140a5900a165c0524d1b9a363292746cca5194e3a346464e4583fe3912744cc8d192e324c6458ea11921375e6518c971952375c6494c3b9926325c6458c3b192139b66468c8b192e3a246484e35994a38d46484e5f9926325c64a8e5f192138c66458e31192135be64682811add37ce64a8df31925373e6518ca5192632546e78c969b8332646e08ca895df323c5778c989b5336a46484ded991e329c6548c971bda3292705cc8b1c1632826e3cdc71919355e6ab8ca49aa7323464c8d53194134fe6528d3f191934a66528d291941388e7118c8e9b4f369c6524d71991607fc6b88c909a4f349c6544d25869e07fc2cb8d249a57325c6958c8a9a8f322c6a38c909beb328c64b8df51951379e6f38ca29a8332346a08c8a9237246c64f491f993e247c64b491d9952247464b490999462424654490d9946243464b4d319d7e327a48acc9f122a32a248bcc97122e32a266accd5194527964f28ca893c7278c6534a21944232a24efcca713be32a213ac275191d286e50d8ca8931b26346524993932632a250eca1d195128965128ca8943f287c6544995932a32a24c7c98f1949261e6548987194909666478259192125864b08ca6937326e46524cfb994a33ec64949bb937632924b1c963194d255e6528957194d27e64fc8ca693eb27d4653429f853e3242151c2a319210a861508c908827104c64b4997932e32a24c8c9911949262e652898b195107c60f88c908a7f323c29f8ca692b732944ad8ca692cb2594653495f92be3292298cc990a62323a131c28104c507160e28c8c837b32340de8c8e838332340e08c8e837f323c0df8c8c838f071c64641c3838632320f7c1ef1919079664681e51921087e10f8c8c83cf32340f38c9089c3324c2708c8c8d3f1a7c64f46098c12326a302cc9b0c0a327a4c4c9891949344e6548ca7194a344c64b4921993e325c4908ca89a4332946548c97194234846534a29945232a2511ca231951289e5138ca893c332a44f08ca68b1b32a42c68c908b1732a42c58c9689bb326426e8c8c89e7323464c84f31925138e65284e31925139665284e5191913be65284ef192513b664684ed192513c665284f1191913e66528c9309f23232111c223191913ae65284eb1931137e65284df193108861108c8c844f089c64644f7994a323427b8c988a7b329c29e8c948a5f32542978c988a67329c2998c989a23323c6888ca68a73329c6478539193116b62d68c988a53323c2948c948a5b329c2968c8e8a4b323c2928c988b5f16bc64c4781993632943c08c8c861f32541878c92862b0c5464943138626324a1e7c3cf19290f561ea8c949a1b329c6868ca486ff0dfc64943818702324a1bec37d19250c2e649830b19290c3664a830d19250e161c28c9286230c4464944db9932136c64944e79926139c64c4ccd994a33346494c9d991a34c464544f5994a) (ReplayFast.packedGroup 6 0x16045194df78dc237dc5d15023915a2fea810c1410315407e1fc838f1ef9407676c901b8396406611c802b1db140362b9900ca02f0b2480ac9052027149c808c53308bd403e4df8d8f12b21e12806c57908bd402e418836ca013074c10d50078fae15ac0a08292a007087410d86f503a607443cf86e117962fb45a58457157b0bc41e44383957a0e0c3644ffb863a12cc1c24bf786da2c765ba83b598b62c721c1cffb157a0e0c1c48fe70f6633fc0a28bb714723fdc4a0882511be144c29e8bf708be0ed442185dd01ae036c4fd8a210dca3a442a5855903ea0ae2748ce9107ed3fee7fd87b30d813fee55e86c897ef144c1e98bf70ce932de3ab8d2e97ef22dc06f83b4957b1ec467f90031fce1eb43da87a1157a20945fb4abda0063f8c7f387ad0f6a1ec43d083832012401c33a8843108e388c5db8ffb157a12cc27080871e6d2af65db8ffb028a0dfc1c384ad00d6063455e8c3d16ee32dc51f89be9ff7022479b84b3099e3fea804d0031fce1eb43da87a117ef05147118bb71e5e1d5465b8bf7099e022479b500781be1952802c8470bcd400e3d886c09fff144c1da4b3d987a2cf21c1cfff0d921ecc3608fff0d921ecc67f8fff0a5614f422f86c90f660e0c7f38bb71fee0c3c1ed81250226003c19e8fef06fe40062598f369fff0e0c7f387a10f621ed43d68fe31c460f6c1878cff0d8205145db8f2f0eaa2fdc65b4ffd84ea0aca65bc755028a12142d1859f0966134426285590a9a079c15d845716962fb45e58cb70dc234bc385806b1a1e08e40e0878297ef2ddc5bc8c3d17f22af45fb818d101201ac0438fef0f8a1f5427081e7057612947fcc2b304ea343a5dbc1450ab623fc3e9859f16e22ddc5bc8c7f187a2fe45db8abd17ee1a540c6861b10113cbe51f8f2e87073f9c7fc87b10f6a3f8c71183db07060d3c67f86c1028a022479b818d0966133c55e8c3d16ee167c2ad8ffb947e262c4df4383806e33fc360814501123cdc0c684b3099e133455e8383187a3af62ac8ebc9ff314ac29e845f0d921ecc7f386c101123fe45258cff028a3cdc0c684b3157a30f45bb859f0ab63fdc4c58d0c9ff302242678f3719fd3fde51c8f2e9feb0e1425582369fe7292c4a04ff183ce08da7f7c06b010e13841c24fed8f9e20227f5c55b028a23fc3e9818b157a30f46428b7717ea28542d089a710113fa655e8c3d19093f9e29b8fe58f6a14d27f1c7b10f6a049a7f0cf1f0d193f7e240884506353f762b8857708bd3f6e2bf841a9fb31ecc6e24fd7857e195a087c10f0242003a7eac2611ddd3f4e20a841319360c3c1ed83811dc701547714fd1876e21141bf4b6d96de2db27e7c2391a1e1c040e54fcd874a20a21a7c845069d3f2e2f386749da73b4c0f04fc980c221ba7e3ca0d13da26c27e2c4db15dd3f0e6fe8aee9f8315dc5774f29882a3ca420d4fbf90c60e147dec05709613eee4b689c29f7314c429284e7076d3ede0a186929f6b0224042878104713ece0e082369f631ab47d7c8cd12693eb62c7841c8ddf00543778dd29f57219c1a54fa9810a222c7d3c18f1f4b3d0c49b44eb89d6256c5278d849f472fb45854d0391de340a7d0cbfb16f72df45bd8b9a9f3f1d647cecccd070d3e2e045888d06da24dc58e8c5b18713e065f88f7f98ea2cb27bec38d1e993dee0f482b29ecf1dfc6c24f2b8f8a0ae214dcf6712760a6a768c3131ee52b0618e83f892c7258c18985d710910a6e7b38a5114960a6c56087550d812b06560806b05363cac36080871ef5352e091800e95830a6c7958f6714a228e4230853d19fe1f4c4048d2f17f604fc09c8b7d16f62b040c780f3000e3dfc53b4bc9957a352c404429b8a7a3cac7b38a4b14a228e45e48ed100d60a6c23080fb1f0230f455e818b007e11e41c384b309da021c03c86b50fa604e4404800717f629dc5be8c3316f62d247be85a085373c6c22c873b0eaa1d6435a84ed070e11fc1858313062208dc11d80fb1052018c7c8834d001e0a6c14c83af1d053b467b38f2b14a228e452584611f1614f407d8ed1031e1cec3ac8abd09da30f47c6838708fe1ecc15d823a9f173d9c51c8a5114963cac2308f871da214f25e4cf9317923e72677c06b1d0e02aa5e4cf671472156c7958a51149611847c5853d01f62f2435a8cef028a2df4560818a99df32245e086b50fa623fc0a28695142a1eac3cf804519dd3e2e7b38a390ab63e2c7954f9d9ece294451c8a4b0d8233fc3aa87d310122fec5be8b7b1f263e6e2ad859e9f2f0c2c1bf4f9595223222768cf8101f63b4255fcabf07922fe45994f878eaa1d640554f679f2a3d9c23c847108b23e1c6eb4f679ece27f2786c6271e1a19b22f1c02f0bc53e567ca855b1f2d3e660a2818a9f2f14f479584591a2203dc23c8471070e01ac1524f9588b611f44a08cd5192d3e4e19d89fc9f23050c7c68f8f9b42062a7c6cb771c193dfe6198b491efd3b4661e8abd031d2f262ad87551f0203ec61e8abd0316063c09b8ed114ee30cc5e4859f16f22fe45fb88090f9e1f243d586e09f1714f47c4c0fb05493e1e4fe8f85870e3e0e02c834c9f032ddc5fa88090f9e1f243d586e117962fb45a58f7f8b3e3df62a8855708ad3dee2768f6893fb11c44fe447788ee12041bf4f799b6e20227bbc54b0ab615740b3841a9eeb36dc7984f7388e20e1a7b6c109022a))))) (q (q (q (ReplayFast.packedGroup 6 0x30263ac8c9293d729244f54c07904e435a5f6c10b1dc92dbe13b8c8a96bf2dbc5af4ab596de2ad2556cb6f15592a865b78aa0959b2dbc5664b0d96de2c32595cb6f16552b665b78ad897972fb45e54beb97da2faa5edcbed17b52e9e5f68ba697232fb45c84b8597da2e12559cbed15652a7e5f68a9e95af2fb456b4bff986630ba5fecc33183d2e966198ba4971f30cc5c74b0998662c2254ecc3315392c9e6198b26962b30cc58a4bf9989e336a5a7cc4f169d115e627845694e7313c5394b8d989e2e32589cc4f16252d866338b60968f319c5a3400798ce001a5d0cc6718c92e266338ba09703319c5c04b0798ce2c1a562cc6715892d566318b5496fb318c5c44b0f98c62c3a237cb7d08dd032e5be80ca804f2df40134af796fa2bda029cbf900a52ece5fc8bb2977f2fe45df4af597f22bd25e9cc3d17a52f1661e8bc496c7316c5b14b5398b62d4a547cc5b151d29be62d8a6e915731d4455484198ea2102287cc750a1d2a8e63a8aa2952f31d454b4a8398ea2a0a5e8cc7f17a12f3663f8bcc96a331fc5a84aa598fe2a92549cc7f15252a1e63f8a869157309c4554bd3985222aa5e8cc251155218660b8860979f30644304bcd98262182420cc0910812f1e6078840978b30344204b65982221025b1cc0b10812086603882096c32ffc4104b5597fa2082391cbd30e452d4e5e8872296a32f3c39146e1979a1b825a7cbc70dc12d1e5e286e08a1f2d8c2874aa796ca143a552cb610a1d126e5aa849a88df2d4c2374aa3969e11ba54ccb5108dd115e5a3845681972a9c0654a97954a032a549caa30195014e54c8052951f2a5c0294a879526014a013ca8f004d2a0e541802694df2a1c013400794de001a6e7c45d1b9d38a651b8e2899ef004c67b50979046425a6e4ca371b9143b651b89fa9fa710ac7e949eb88b227aa753c0711d4d397e20f8e5ea1a3050c8684d21946e34826f6ca371bd93efe19f8fbe943328647914f5791fe3d5a7d8cfb1120d43ae1e58df29f733ee429a4d13946e344a772c4291dc93afe20f8ebe991709d464550e9a02242f27cbc41f1f2d40de15f9036a187293c80b4fef81123fba766c0fb1d99351e3eb8d469fa311dc7e84d2b8ab634aa780c1411e01394e3ac8e529c171d647054d4189a2350267ec55f19f933262678cc8a17f28f48615095947a42fa7e2c4271f8941c61689094a09f10848384f7188423dc25a4c42116914136216904ca087296c82746ef9486410a106c20d0ddd1a6e219869a866f0de419b42ad88660ab2750c1791d412a262108a888c270afc3094f9388563e4a737c1091cdd354e16f8d529a3b290468e4cbf884632fa7aec0211eb9391639b8e44a1cf15f474144dd857e1372872c2591ef71fec7bd44dd95de13742bc85b8a04b1f143e99024a1c316c42d490e115dd438e0b9800e9a9704446a550e183ce12c286fc1e7056d43762be81790835436e0b7800e9f033e041e250d9863e0daa86bc7ed132640b286acba30c8d434e8489020a1a31f5469750cf932a28b2866c2f30785432e1c58b4aa193106c06b83b2a18f0bc41b650c583a61f4414a50c3a17a43062998dc0a17f14cc2938dc109ce16e285ec5b92177149c56750b986360e0285bc7591ed542d60358186a1671c2c37250b1894a2bba7e2cfc5210142be2518aeea15b01fc1798b2c98fb31fc63e50ab8b7211c42a4845d09fd42a62f8862aa14f1f5479850a595de136c2bd85b8a1471fb437250a1843608740e881cf034e0694481509f8b7a18b284ec9751369426e687847b039531f663e8a148a3f15fc83f8a2d0836035c28f83b2a1333ce44f9509786760dfc1c283b706223ca256fcadf18b62bf284ad0810a4a2b3a808c5770ae240425dec1430faa423a5a0c64703c22e8c569cc4f15a51c5647f8bfb17ea2fbc5be8c3d18fe2d045de8c7d07f21a5438a8a14a127144c1d950919b463daa847c7551a5d42360b8800ea1170254844c3390709421e6d1818a9f2b0e3c4e588f514263e541fb4a71904218045388bfea10b18041998b9117da2c5a841c323063e3ada840cfc10b7141fe2bf8414970730cc5c1507d9cf23c1283dc085031d1c562f5896f0e2941e62928262a0ef045c0074bcb97961b8283ac4bf20e7074410d506f858a41bc406476b8ed61b92838cb4920df148c567506d89e60e12835c1870266106a834c88519e93e8e0438e0895973e8c5655067810a3ae2832cc951019402e41f900a9ee332545a4c5b90aee390253bc1d1039e074c0038a6f14ee319c6198c4d16923dc469e4f9786763e5a831c9bf20c3369c492505f8afa0b142dc505d88ba11642a44aed84aa0e7c5768bed1651413616a904ca0b70afc2be9040a0b33b646b790578e6e270282ac08503092ed65da8b3596fa2cd2829c3c520a33dfc55c504f85b241367e09040a0970bd44438b2ca0930c8c1b54b2d965a0f2280fd01f07ed411e3f786e4a08b1fac3725043a08215ec57750418b7240fe26f8aeea07b1be401181ba9bbf031c6ef503b8f361e54147503987160f12747c2f11d1d2d2e5a58456a06f24145774fb580d63ed281ac98b15dd40ce0df8ed8a06303ec0c7502f828a34ba816ccd91466146c4f3502985aa021c814502b828234ba814c2d5152a0afa596c36d165a31d458d502789760daa6eacc631ba9105e6318416a04b) (ReplayFast.packedGroup 6 0x13cc09491e124662fec2a08f58a4673dac3da89110afe448c1c28ee308354786279908b1a9504a62798bc91d020b148f0905f0afa24ec09480cd01a23a0a094cd3902512f260718cff0eaa3a040a28bc9111e02240c48ab71576360473f8a310c5617b45de9231911e05143aa92190f6a1374523922f91fe3d5c73c87a1240a3ce472d9201899226da5e4ccff1d02038c3aa92010faa2f24810522d97ea2022915c69507ea17b41c68cc6a453237c4a0520189e633fc740814501c60b1490c9213210e4802913c3bf244b0e3c70352239dde48860f38aee8ff307a43fc82b6a43f0794007521d8ff21b9290dc17304ee3bba90cc2c514a6485e85e92158af2404a909ca470b0216e2908c30f06fd483e4e789cb1d6d48365778dfd0826106c4588aef0a4a37f4209838503fe0eca094c12900660e1a905c8c319cd48267bf83c8a40f095c69c50dd92264372495c825104624aa902c7ad0f421b828f0c4f31a96079404a8d0f0472306438091e10e4a1e0a901c7010f0548063aa88090f6a1f143e98d4b02ea47828ffc1e30429478615f84f3012a07948f08d0ea3fb294c32b51fb8f5a1e848fcc7cf0dc147de5398ba30fa623fc34987a10c8d47d66fe8feea3e7291c85251f1907643e28f7cead0c5547b6044888f0eaa2dd45bb8b79076a39fc5188da11ad60db4315862d1cd2202401287170d0e47328f5cb8317cd47a62678089111e1d540c78f09157636842a9854d076a39fc5fa836d0c5618b440482f10e2e1bc43c68b4ca3cf079415d859f0b46152c2598c19056d47966cb854123a2062c09b8ce0a3c7038c15251e184e60ac28efc33902e6106a8eec59f0b4615442ab84c50c95476e12c845ea05f1f4c81751d9856e146415851d781ce33828eace4d0d1d474e3258b09060d414e09b80e7071a414c0c551d18b3e168c243854d239f13145a551cd800e105c5c58b7f0c06206c4b890f91359472e0038b10a393339c5c290f8a38f20dc2e951c58bda3b52869c64f001d2a563aa8f6b17f62c0c3eb8141152a15ac869806b010e0224038807d052a03dc07384f3000e07341688ad10472343c0e087830e1607842428aeea38704cc0c551c186160f6a8dfc7ad0fa22f2a8dec0e7031546ee7b5855d1b3546e638e8984a36f2cc45bb51b58dc618428c2ca13230a28528d9c2f5077d46c60f18335235f2c5456a51ad97063aea8d5c7d3101146a605f8694a34f0e1c1868e30a34b14741d951a38f462f2a5ebcbd70ec146864e78a10a33f23e4774519d892a07828cdc5632333273c50951859e22229c8c25197871e276a390c8ff02a615ac3eb8d7316e238146c08d5504620a541fb83f91cee271450a879d0e4201341c7849513b6078456c8c6ea32b094c3008b8f15d5464e0a49191847e0a4a8c7c9b71ea226d28c6c1a5010208728c5c38d01d60f128c4c9550ba6461e5c28c46a30b22641e25183899646060d3821ca2ff260c50a517d8a1a094a8bdc4f9070d45e61868386a2ef13342d051758012002c0bf51738aba1f5c3aa91719b3620228add15b101145be6e8916d8f5a45ae3d08be6a2d30bcc1e450b99e3642e28b3c38f1d3d4576447915d1369459689583daa2c7174c0f18ad9170d45862a7855522bf396c62a89849fff3ffc1ed515d8116086c1b58495064626128adcbfb22b3365c6b9515785e60db28aac38b071e3ada8a9c8cf1269454652482d92149453e0448fa6a29b2e9c59445718ae238fa767cce12296339c4e68ecea29729fc5d486468bfb2fe42fe8a72a29320243ab91478f6a41c28a2cb492287136c72051418e761d5c27b8d84a27f290c29390131af644f64c58d8ea27715fc67c841aa273021c3ad9130a26f222c71b513580be01742585133a026262c51e8d8e9f7b01647de5131911218b2897c05518fd44b62098e8310ce248a895c8b70ca944a644480871f4d449e4ac89570bcd449647588e519cd448e6fe9012a2431ebc3d186e0a23f222408c511d810a408c85b511b80d602ac87b818ea2330024006812882334404798410d82320434007511782ee0ce420d4a9985e2069c2638a99163e0db288ac9331e0a444e59a8c40a22314cc293845f131635ec527910f9b1e44363b690fca21734348838a2d221327e44df51079236245441451059796314c4c1510385260a5411f824103a2240a627c2db217d059646582f5189d057e0b2815f001d44066a6893693ab338453f8ce713aa1b824f4c9fb0a2e27a287fc90117f230c287ec7790dc943ee37a8bcaa1f31bdc2e950f791121d5455d8da11e8239fc5fa8c3f0c5a18ac4048937127220dc42b86f10f961f4445f8ed4a1eb26243fb8cd8a1e721fc4398e06a1e322fc877c8e51269435e27a8a4f1b1e13ac6c28c9312ae12b4435834d1f06002418d8386a0f31f445f3500596aa17dc20b4ee5831e063407380f30276374275aca430d35373e0f686e499b741e413f4c939fa23612645cd8d0be62d5263fc02f001d31d6269875b1e9e3ad2633c14118cb24dc631cf430319316e4638945189f24c45b18c38987b22244468c3389ea0e1a617ca5b111224e2614c747184f25cc4da4c2597962f9c67382fb1ba104960898125001d307e01c90049833017c1c2476b8eee1daa60bcc950b71304e0e386e49823262c7204c0f8a5e39d2606c33b1e520e12605c42b1b9d)) (q (ReplayFast.packedGroup 6 0x63c0c680f701ce03cc099813f1ba248d44048bfb1b2e2dec929c29b1a2247746fe8de6a46b1f143e992470b1e28e4488825704b23ac474189df0765329e3aa8abb1b4228c45fa88090f8a1f4c2c78a39122248d4519888f099e25bc4da41299fd63a0454a812919fe1d54929806b011201c403e8ca701ce060c53f87a1179248143e6880917ea3a4c9204ca78eaa49546538808a4ab2fc45fd8f7f1b2e15042cf85a30316131425c81391ba233843258b0b0a060f141df88d5060d329e3da91e105761f349028a7f016a04e4007818b037a368413f8b7704b2168c2a284b3194d494e3aa920b01ce03cc92588091a5e2fd409f8ead24a329fc5c387ad17923aea925c7c70f9a1eb45e4920517ce29fc5c1813f24933aec752818ca4171d540c782a50f421eb455c8abb1b423dfc73f8b7717ea3bd42d18809098a12e43e692051796396c28183c511aa482a7f5ce81152a33fc3aa9239249a492c044807100fa3fac0738ce1249220245fd924f9b2e4742924c7c50fa649227f5d239028a3fac0c58da117ea20243e29249a48e095c12c9248a49b1d54926807100fa493c0738a7f19c248148e887cd1941493e3d08145031647946d08bfb16ee20243e69244a49b0514697818d0f1a1f346d08b77248948e607b9238a49705143aa8d2f0f1a1f340c68da116ee49143e2902f248e095c12c9249099e3cda924c2bb053634e422f858d09c2079c15b8c1902f9491e15d8d110b1a079c15952458f5a2f2c8e8524395020cd2920c6950d1e22848a552378476343c39581fca463291c8aec91112812a568ae8e8119fe2a5407b8755210d484e3d787a322423b4c53f823f051d48362429012a2bb3a0454a80f719fe1d548ae920d010e484c447818f09a62aec6ae83b51cfe087410d918d06da0dac77a862d0c5606a417a8051092a488e19a85d3170a2c5a90dcdfd0835484e67f915d1d022a5407b9237241b2a548f9c7b5243145767408cff152a1ed490c80f7028a062c55d8e7f0eaa021c77a8da117ea1ed451883b51aba3cc4817878d0f9a1ebc8f98bcb09a6314c8ae5201929248025e4c5ed0be245ba54accff0eaa3a045e487d502862a540448d2e952b3a0454a808717922ef467f4a95952a3a0467f8bc909e62ef403591639f860e1254ace8119fe2f2454a916301122ef28b1ca4719fe3a0485282d1010e2ef25e4ccff0eaa3a045e4808922c648348578f3117f62fd45918ae51d5a3b12857c2bf0fa6291c4889213215e4092906d1630afa3a045e48089111e0afc67f875509ba24ec52387d3101234bc5fd8bf5026604fc09c8b230a823ab49118e830836063c77a825704b20ecc18e80f3112a0da48fbca7f05ea20828b1ce81179202244478cff0eaa05140c68ab7157636046ae83b51cfe28c4762862b0bda48c25e4c2bf1d022f242be921b1f8a24ec8b185b1241a05b45778531001e37f41db831506fd458e2be84f315de37f420d906b870a05b469c4bc99d0233fc83580f301ce0afc8fe8755028a2f24035808700e213742798a47070a1f4c47f831d10122fec5fa8a911d260fd41c791f6a0d70afc3aa91631f8a24ec52387d310122fec2a0857d15de37f48fa906aa2c71d540a28bc90316021c6d084dd17ea46ac52341299d02038c0949163247f02242678eeaa2c73a043aa8cff01c604a48b19239247e01c403e923b17e22fec7bf8d970a82168c2cf818b098a12e409c8dd119c2192c5858503077e0f1441c8306a47720243e987b5247548fe740875519fe038c09491632472063c3da8da117ea202491ec7d3247728e491a5239828a062c6d08b7717ea168c2cf8809098a12e4919c54d0f9a47a672d9120a2c73a043aa8cff01c604a48438d4b007a458c04384d1031e478c55d8da11aba2fd410e821b1e621bd4248878d0f9a3c82843c7d50286421c40451638eaa0aec0f2916302e6478404484cf031e3c246d0854b17ea0adc8f3c7c5101147860b981e50576025419c8f5f00d231cc6f382b70e5a19da8b1c75523d2051404a818b1b422ddc5fa88090f8a479a094c0e319fe3a04094808723c248cc3da8a5322c6050c17281871b422fd485b89110afe16e4809849f0946340428f5163a4663a04094808701c633fc3aa9239111e134c83d8abb1aba0ed473f918d043a086c1b6836b0c5618b40d4804f14f60bd424a9162a47347847408cff01c604a491992378f6a294c91a8f3117f615047b052358fa6375a919d1e11d0204a404380e319fe1d546a592332436050c0c38da117ea429a919c08720f62aec6ae83b51cfe3b1290dc2bf0afa477c49d8fc4a3c33a04094808701c6063c55d8d5d0eaa47848c18e7f076a2ae47bf8cff2436471e44784d3043a0dac8c681a9063e471a90dce810252021c8f087b501c6063c55d875519fe39fc77a91f2a38f1e8c315862d0bda44846c68e5b16fe471c81c51f3831e2aec6ae9183156e360455c8f7f028a3c1c3d187af0f9a2f2c58b8b0b202612145a5838b20720efc41c8ce7060e23dc000833307e947867408129010e038c0c78abb1cfe0ed46ae8cff0eaa3b145de8bc89d8b223c269862d043a0db480586f900460bc47624bc9857e40bc8f9412999fe1d547408bc9025202248f087b521a248622b6ced3051e0a54120856ca3c3352c16890d10afa079490d41299792038c67f87551d02) (ReplayFast.packedGroup 6 0x48ec4ab873b1b09077e858812903be4a1651f8dd683bf33fc74088670fa6077c3ab88091a5e2fec09f81391b2e15040c780f319c24944688859f0b4612148fdc55123f549469288e80a50720ac64d41dfa162077c115c129149613e44338ff3193624344ab8d0d1b4e3614492873b1bfa46ec11541df99fe3a0443381df0c9f050c2ae8db083bf42c409484f92116352c67f8e810576077c928873b16be4a0c0b6864f10514a0e19d8f93076d2d7e69c800f037a08ea327c3af0c9e095c07041df857642c409484f92116352c67f88671d02208c928873b0e7a077c1bf8fd1070a0c4c4e18d3918e605b412b8eef1b52079c49241df857613e4845831d1bfa4a140c68ab71b4248145bb8ad916be167c2d1848703be1364230845f04b209fc0de800f016a05b494185f1150d4a16099813f02724a0e41182bb09f2481453f801101e6003c15282570d62152c777821f03d20e1c4928845138549463e988091a5e2fec5fa813f02721504756818f01e64942858ce8110ce04a467f902921621ed494150b1a1621d5c740812910ce33fc81481451a5e1f343e39255250728fc79789412503255c4fd89e1143649de66689bea4ab05140c68da116ee1eb42cf8f371796154c2a691fb89862d2a858ce8110ce33fc0a2818d1b422ddc6b990b09e4f255c7938d0ca3eb262c68850b19d02219c67f8129205228fc11584f91e5e44347c2506383ce3442115c4f9070a324c69c822b02221ac27c2c8231b1e3e146c25029828a06346d08b77156e3554725855b0fa623fc4e2902f0b421a5450a87910e7a1d242f7848d2209298e8fd880890cf04a47408a5909ea250467f88df14c601ac0438387070a0c7443390292162375c64d8dfd108a418a858c0f700fa01c4043814503162adc6c08e4b23e61f54915502985a242c42dc4a63825229644a08a631bae326c66a9029192f1ed42938957192d40a60948a5919fe375c3e989411936237c27a8e81206e3f14838875715de09ec6fe880906fe2fd44238e930cea18ec7db4a63825229644a088df19fe3a040a28a630faa063455b8e4b1f6e18ec81487b521ae1cec8684f85908a262c7c25029825229644a084f515de4704820827b05a219d43ab90291b12262c42189bea38312942548edd9fa226fa531ce81025229644a08cff206e47cc3ab8a629b6b37dc3234a95871a0efa531c4f514b240bc6c487b51a1a0f664c5901282533a043aa8cff152a36d45319255152a3a040948cff0eaa49dc04384050faa050c174880917f6365c58183d923820a6c29591f508bd0f66035812507b23b7293ec3d1070149de7408cff0eaa434493b51c1a4fa49fc2a3830b08e227f41ed8407238149fe1d0851707b63f4c187830d06e20ce419d8c9b1052003c8e080d9117149f62a585110b3a0a542a384b3039a0c2c23d8d0f24f70f6c93cc3a31a7149de5319255152a04a467f875524762fec6cb840524e313442d15261861611c47c9847d07b60e1c1d280ad105200bc4244405a4e2101414d852b18e6498422f4405880a05cc0b68d3924eb003c186927387b6144c2038f1b0a8d101620284ed18e6151c1d08e3f06e20f6a202d1c118e6101418590eb07b547066e18e751d060c2c1d18d39070d10166398405238149c6089812507b234e476e526f9c7e117a936cc730825298e54a8e8119fe1d545318db5911e02242678db524d71ae47a08d6b24cf18ac0c686871011298e09486c924aa04a47118dfd1d023fbc5314eab800e33845688b4b03c2273c4b98a1094c749540948e231bfa2a547408cff0eaa499c3ea880917f6365c53183cf21d60e8c1d284b30b3a0e0466882811d55298e54a92550252049c7118dfd0a760f6c6fa830f14c6326c4a05269803e3922933d25502522a547408cff0eaa498c26892652497168c5ba8b7716f235746d08d6b043a0634404801b0272492a932c4d11dd5498e711837924c313846fe90eb1fa5497e25c925d8aa6168292dcce123a149662c3858d08bd2a567408a95011204a492a91f51c81495e185837ca4ab3a040948382a4a70f641c34a959d0233fc5de8a949c93392408351b9936a46e4315523d866646be8d781e0952b04a454a8536a463472c19a522d86da42be1da8aba98eb003c69c9178955720dc3164a95825233fc3aa8e81152a038c1c1857d215e48b44048d2f17ea2fcc099813f02723ab4518923114fe29cc5c38aab020e48f444784d320d231d291ecc0f1276370c2d79144a46303c429a522d8fa648c2857c755070615f4837893b148e1f4c4048d2f17f62fd4099813f02722c8c7568c0f0836223c29a831d0c5a03c41b5836919c2132441f8b0b06112a563aa818f07061ed46d090af245904a667f87551d022a5409487d5210e434440480e701e601c45fd8dd1246b365c7ba520b897247862aa85a09eeb168c2cf84c50972379e2a7864a82533a0454a8cff0252021c2688de71fd6329c0c68f750eaa1a1c91e888f1eca2e7c3154feb89a23cda6f3c4d1010e1d5490585a301ce03cc5bc8d6b24962022094ce81152a33fc3aa8feb0252329c91a806b011201c403e923d10122fec6cb8de7031603dc07382bb23c237449298d1102da13840f3800f1ca306f46874de785363a0409981391ba2168c8ee84c50972379c3258dfd1ca148d67408cff152a3fac0948ca70eaa))) (q (q (ReplayFast.packedGroup 6 0x3d7c92c48c3871e230c1e25317935a31645085023a046202298ac2f507914c4e1c68ce0825304a4362531185be413a987c2df0d5d4c360448966a61734e419c830f07014c2605886e4a60f1574982c14125d14c0e7c78b7694eb021c4478a74a603021c77552ff8272240a97ecd5d1cfe086c31385ed20c111de23b8968a5f72dd41da836aa5f3001c1cb8b44a5ef357436552f587420982979c1c104664bc6151827ea5df204457752ed9efe2ce2975c27f0a2a151267ac88319e94ba66df818a94eb13443ad8a750b454b9e0078d39062a0e1a972c4590a894b8e1c08387093e0d32970c1450fca15ac349869507f23d24149879b018e17bc2f884950c8e0ccc5408ba8a5bf352c35852dd88ba15128e5d1cb06652a36868858f1d061054099831d151a063296dcb9b16ee2de46d08d6b25ae2be40ef52d7a5b24b5c037807b14fd4b66073813903154b5e0c7818d01ce03cc09f8a7ea5ab14541314be98fd22d3c5f4412982521b02969c7d325a33cc45fd92cf9b2e49c2966d2c917f54b2e741805f082942360bb908ca59313347b252c799c24a8a962c4cd010a3baa961c9cd14194b0678889aea57f2e4c30052bd815641b295dcda103094ae62b58a14a56f396c90252a99b024aa295ac36d06d60bd47a652b39602321a958ce0719ce2f9c1248ce0a55f252475b52ad9baa2b0c0dc52a99aaa0fdc5098389139222e2952c2f305e2240a616c2f319c1236e5fc8c2d11b549fe59e8afe881f11f423c884883bf202439f9204825304a40ef8a3f081e457269fc54d0b3d10164f38d4883bf04a420281df1fe5325e099814318e63a0a0efc40f03be04a42028a4b19fe1f4c64b8c9b12ae14f4295845f24fe34fc3ab929b899a3de269fcb191a7e4a3e74686e4a4ff0c3c66692619bfa0dfa202c40f03be04a494792610809498e6398e74a4c33a04035808701124a6c27c8125070a0e1c6fe830b08be144493f440583be103c67f87d3192e3a04202818d1a5e36843da87ad0f421d5c39e8b770dc2167c944855d24c5101674081df192e103c67f8fe30252101492592a8880b3a040ef840f19fe050c09987d3192e10143ab880917f6365c2cf854b1cea477c93044059d02050c0998c97081e077c094840525494a7e2ab85a0a51f077c2078cff192e04a4740929f251d4aae1d08ccca53f3a040438089253613e40928dc2a51f1f4c7f1929f24964aa40c68d2f1b421eb43d0873d16ee4a3a954c13302861ed4952524b8eae13349258eeaa54b388c27292a4a54f03c467052a5857614ec7118c7303ce19dc77782751c694a7e6e184b309f23bac3ab924aa537021c044914989f2422a64bc1df0a6e3a040948cff0fa6103c0ef8a5922922fec2a08c9701123dc40c681430f6a0afa928c96f137d325e52c8f7109ea250472085a71b8637f41e98fd295832b041c2440f9d020e0c0efc129081e4944525915d081e49440948e81192e077c044929b0e761d5c94f52a38b46167c26084b5254315445a5529f94963a044a08c9b12ae361425984e51a224a7607b8eeaa537103c928812919fe1f4c64b880917f62fbc6cb8d551496250446f8c9b12ae27ec4e48a0d0b4625bc94cc4b3137d4a5e6d0920516ee167c2d1854f0aaa47ca928c40f24a204a494aca3f22b9494667f8c971d02077c044925125271cf43a487a1240a2f9c945928901ce03cc5bb8dd11b4239c2948cd970f424a3e94486e0a51b254c4f952898b3e4a242d1528b854a3bac944c5570aa247ce2608e5a992f103c0948a59192e45728c0d1910c8d416e2f785f119ce0bd41b6836909120cd264bce8103be04a42078a5919fe416c29c89411936335464b505b94b2022482d915ca2133d741df505b8fa645245fd8541031e063407b814320b5432e3fd86e512b227ea858c9e113f541867908d8d000217c45bf8ebaa0533b4c5e590cb1bd140062728d109fef131c8c04f2784a62b9c5d4440f9d02077c0448129081e33fc81490611d02400451f8ff71e4e2502830c089028a06346d08b771e6e167c26084b50a9a396c57c92891a5d2be63e69204881f3a040ef80890252296467f8145081e2be4830875721a234bc2c087c50f6a149c8098d7b131644246a4506195f247cc3ea902b0f6a1cec89f4af98dde0b4415f875710cf1f54815440f9d0204a467f814514b2077c04487d311fe08ac20780f7031e380c77b902f156e17b43c787490f6a38145f39219200e2e9457c823f071e191a207c4dd20562be40c6873d071a0e2c29c8ab7240a1e847028ae704a6401a115c757205d077e0948e8103be01ac04384f9070a08ac8588dfd06764a1427c87b514963fcc64d895720c23432115c12921624a1409488671d02077c04390b119fe01ac27c8385067637f4845838700fa01c411587d3081e20a444a928b028615748dd859f0c362dc47028e4b04621a3c3c980c722954a2e6a5847905760c6c22f81bd04b209fa207cd4b1bfa0c4c18a845f001e096c1d580b514fe103c94391bb25131cf4902528798e605b4741440f8fa6237c207841101c218ec943855d1f6e3a5e74b859ea50f0aec15a8eef247707a46d950b1825242c451f81df00d63a0404384f9070e0e1479788451f0a369c87e50b190ce3a045db8cfe83bf3a0443390b103be03dc0c78eeb1b422fd425981290f6a292c7f98cff1936) (ReplayFast.packedGroup 6 0x6b400353a5974e339a9d1c0f31d3d4e8658c9398a73b0aec9ce51efa3de2fd29cfc1bd1c614ca64439328a73b06f4119539b8576079413f8ed90a2a2c629ccc2bb20314e5e2728e22a3db133c9868d3b026e47b219fc33f133221ba869c0f725d1182e304860b21a620a29cace3103ca0b0c158532b939e27345a648d5928a235499553938ac246629c8c36d06d60c84952538f92b21b929c6c5ed0e8a18aa9c5c2410abe0a4a9c4c98914654e1e46187a91da94e062f78e02a6fb25c44ba833497032e042e9412382461b129bbc9cb13e54a061778cb4a3cf256482350ed847e452a7e4c07d19c119c66708c6d19ce27741ebc94513e50ec617884c906d90d0e09e81371ba10c5e191910483e707cc03441239d020ec433883d723ce43b448881111a96048c09489a1085624fc339852d1a2214fc2c5898b06860c5c680936d0766212420e8fc91051479e1d890ed122204a421783d70ce204446a5842b127e038c3608089267e33fc962818f1dd6152c2438da1096613045fa91e713124a04843854f26b71cf495b5281857607940b98eef0dca09cc3bc8ec6a1db038c1d883d7025210bc3388d4b08561b04044933f19fe4b14775854b0aba12cc15d81e502e63bbc33b82731c6940b6094842f085633fc36080890eaa063c8438ca6999f02243aa90228ce30ec41eb902d0f6a244409489a1085e24fc3398671199e27844ef8de10a8643b42388829130e26fa6f0c95912b6255c9c186e508be20a468583451bc141564f08b191d1a27e49bb502d99fe04a41d8842f0856038c3e986c101124a2c81187278e7a44821ebc129076210bc21580e3247e1b021d8c93f0252415436083d7024e048c6a58111088e33fc393902d26fa4a04338852d1a2214fc66683b1131634344df831b13f24e049ad537d81c605140c58da117ea2ddc3aa908710121f149be5385936e26c443b8984a6fb167c2d1854b0966134404a82bb03ca0acc1398d0ea05b1c9c360812920aa038c67f8145031636845fa8b7707ae049c2238d4b127e49342d18d730b3e4dec2a685530a9612cc8f38989205a361439d88090f9a481472d84c321f940b64c3902d26fa20a44f29382a3cf363c519873b23cd4e0e4c4898b0dca257c22f53818682261c65a805b80b621ba9bec54b1d624df43e2870710121d5c04a82bb26ff0794687502d904a257437289890ff640b29becd1b0dc94dee49e8128a6ef369c3724727a0aa038c9918cfe87af1b0482a80e3025233fc0a2818b1b422ddc1eb84371f361ed491c8129086e24fc94086730ce21c9c66689e1199f4ddc4fd4727825210dc39389fb137e277c4c390ed10511c9e4ac895b12ae4ddc4f089df08be20a4372898b067e333c393886ea6ef255c4ad85431c2e144c4c3935b917220a2876c957081e43b44f08542a50324fc9408d88a4731d5491c43d7a0aa04a422383d6a45f255c4245103852a073c8815055a45e14e49ad86c10eae038c0948441087633fc0a29055157639fc1da8d5d156e392c6c08ab91efe02149178ff726e6471c9b7d37726dd4de68658eb0a6df24fc9b78128a6ef0214868536f8b02404c2d6936ea6eb1fec51951c78eae3fdc8e35373828a23fc3e98f571cf21a5472d85ed22414d9610d821508ca069472d8b4b0dc217ec670535ba45e04a4220843b127e33fc360936526e214e49b2814501c602240c48ab71c0a2ae47bf8abb22324d34909935aa6e304a427b85a520264dbe4c589bf26db27e44ab8d8914594dae3b689891b1d484e3ea8e7f0eaa223c316862b1dea17b42f89212a1b312f486c52138f461ebc5f39013090a3c14909883705e6489a9b4d35f056d4d6e2c082c50a4e404c0f3935b1ddd4d9e2908260a6cb14e43e9814501c602240c48ab71c963604702911916824d34162908f09ee4d943b681e9203202bc11c53658a4e14cc9b1c2c5201a117c0f38676a6c33a346d3876d03d238d44ad901a96831f540a288ff0ad6401c7db8e790d2a3d241fb8243047e1c7c027838f16814d7e0f39012a6bb36342fa8416a6b7033c130522f825211043608089245e1d5c67f90d101121d5c81780e30b021ed46a5935b0f8a408a9adc2bf04ee2bbc0f882b2a45f04a422086c1011210ec67f922f177a13dc3da811105a2434439d935aa45f0224071814503122adc6aa8e4b1b0248bc27b935f223207949ae854b0b02403447f87d31eae118473c8695142a2d142f785ed1c014d7e3da8d4aa45f0224071814503122aec5188e7f076a2adc6c08755111e1ed477a862b1a9617b40f2922f0b024d742598acf06d60db44da8501063e0bc48af535d858a09f413b8d0f1dc63bba917c145245d4d6e13e8ec6a6b31db437253578ff61b929aacc7d156d4d4e47e83230d260fd40648646a6a308cc6e381fca69f3bbc139876b04654d36066817ca69728c44da5349962a0cd29a3c9cb11e6284a9a2c2bb046619dc0df8c72984f1d0c6135343928e1d3c4db534198e63bba99fc089054924fe49f8128a67b0514974533b991a08e299cc5ed12e61a5450a9337977e321a99acb711ae54cce03e8a82a6274c4c5a55323828a4c8a998c8fb19cd4cbe5e58c6d13b54cb61df83e106cd4cae442932985ea2102993c6770e4a0ada992c07d1ba14c8e0c593219b422ddc7cd531f90122fec98ecd971f354c6e5828306a633)) (q (ReplayFast.packedGroup 6 0x4eb2927c0cd269a0024096524b80f60bcc9168188a42701bc670449b963e126a82ad0551695436e86c9390a0ab2e142e84edf86a60fd2362c38f1041048e09186c49d03392c3494deb94ee0a526d3c4cd06d933fe2688dea943323cc4554671918640e41e2838d0ce125ae19982531c362c5a46dc9fb0a7a25aa433c05d001d1e16670855725411b0639b82b88bbb05d486d45c59b123ac2223c58f26e908ae1b5836d06460bd4673412998962d2c2e28bca82473a041158867147233fc36081230252177446d8447085626844888a191bda14fc6888d0913163404516936d137e361c82a849f0e4a1e1468f86fd0ce9286607b92c5145613c458c8d0913c23ac48a0880126f1111e2ee86c10456219c51c84471432484c9bd8d111316138c76f8da71b1e27e43928cd8a48f28cc91cc58d1a21484e433822b147213e49da8bbca38f027c65a4a198252111c21b822b10ce28e467f814511b6177407b818b156e36847028b7726f628642ac87d527160a542cc8f010966122c1218a2b0f5e43142618b4ca05b261c4144a198bba08ac4338a39143226243fd8cd91466278492c8ccd12b6369a50cc22b10ce17746538129086e236c51c86c11dbe261c50c937913c2277c4fc85431a2a20a437286fd081d286650c895b24b13b7e8078e171999329e51c84f914573a345de444790ce236c09484470d92236c3608cff028a02240c68abb1aba2adc7028a2b0ab21f549c58293047e329c3ab84cd2141329e46d81290456219c51c84470bba41544fd89590a562c645ded36b0dc928ae9bd88db02521b04115886719fe0514044818d1b422ddc55d83b51aba111c2ee8a2b0eae13347fb87a3043a46340d485990a9a154c72d92fd170e402c2e94a2b947214f482a925926f124fe2a9831f07f1236e2ee86c10456219c51c8cff025211049b8875726dd1776360822b10ce28e467f81290eaa4dec46d85dd086e2684044888f099e0514935930d1a5e317c2a587c5136a25bc51945dd91b6219c1158a3926f61b043aa8cff024604a449f85dd0856022444784cf1eca43445cf8bfb194e499a2eec447145617740438fea94571d543ea908721a2202407980e700e22fec670924e8bbb3b7c9238bbd04ae17744ef8a2b1a21177632a86750bba20a44ca8d108bbb177468889970dc93b7e0a287550f8a34bc404807d00e22fec6cb854125b2496a5dec2bb1466491c150925904ae13b469c8f5a927f236c4338cff0d8248e407b902c91b7219c29c822b10ce33fc094842f028a1b04220888f011210ec3aa812301ee063455c8ab715763dfc7028d5d076a39fc8e38ef50c5a484c2dd8675202612147828837127e225446d493f858a160432a8cb101ba4d7c77748679d024dec360822b025233fc4338edf086e2684044893f249605140448bbd1a5e1cf43a487a127892ef6044818d1b422ddc5cd87c5177a49562a5859e9dbf1b040948edf0eae021c925842b249b051492a8d2e9dbf1b04115812302524a5c21587b5028a493451f8edf0ab21f546b992e916ee2de407980e71b4235ac9d888091ba24f263d687a10e7a2f9a76fc4f926d60aec372877903821ac476f52978d8208ac0918129088e022496d87b5147e4f240a190d1031a1cf494b53c98b1e0aec5de87fb0dca1de40e0827f04b20a8c762cb191db12ef67588a331316262428b8b1908be11f437287791b09219e67f86c126f608ac09181290876291c220842f011205145de8757031a2aec6ae83b51cfe3b143da886727914f2e31d8674a79340d42c08a330ff614943728d7b137e1bfc6c753c781ce29fa5dec1450112063455d8da11cfe2fd45de84f70f6a2bbc4c5910e977b02243aa888f0f6a2ef4404862d0b021f142dd8eb10cea149445989e6994332845cd52558f421f3492a53c5979605140c68da116ee3cdc2cf84b509824f0e2a68b4a9d8b1d5c04487b51d894f064a38caca77f264c43753bd91fa381a9ddc0e5198d4ee648c8d86a76f021479b53738a764962949c2bb19464964159528b93ce28d28a0ceb10e5e28b26abc31f06cd08ae094893f045610bc21589a108624a4c67f86c126e602248a0873b0e7a1d5c94593b50dca34442728d56a76b4004746528b81ee4a2c8905373825208ac21586c119fe1f4c21784cf0eaa3de2949c129045610c421789a108561b040448cff252645029b0c18f244f03cc67051418fa62024697902317f604fc09c80f3205f365c9634bb784b22c625a0c15106420fe22c8c5110b2108ae7408cff205e04a422086c1011210ec5db822b19fe051447f87d3127e048c0c68ab71c961a4c31d86750b762d043ab878f228214e25a0c53909ee3a340448145031a2adc7258d811c0a2d0416291eda6c21b928a0c0f70fa6051447f8089031a2adc72586950bde17b455d8e7f1b022ae47bf862d26e61ebc44382f1244e2f9a5dbccff0d822edc3608cff028a1f4c09484410112423a115ccff045640be5db86c0845747b467f893f025210ec22086c1011208ac27b814511fe1f4c0c6902f15722adc3d6873b0e7a45047258d551b1e250c34a896f0bde185450689ef265208d29d9c96d1b0947b667f81290d824ecc92691ed086d4ece2208755011240ba9d8c071027a06328f6c55b23d94ebe17a836ca75b095c15853ab8a562c629d4c53120194e9e0f18f2115a2) (q (ReplayFast.packedGroup 6 0x36041da8d6b07ee0fe41c5838d06463c1446b901f07c61df43ea880887c7223c041939087731cec07188df120a32641dc8a3914661f1464681911df63d521dcc8df120a326401e88fb11ea156c47f859b02be2dcc5ba80691dde3dfc1da8a310c0e3c1444788d7136a381c41089ff199e0f8c1dc8366999f3dfc1df82f305e229fc32582470a1d32664cf84310835241646f88d11116241464c88f11e0a057c7bf8efb1a693266468899f083a32bc1c48a25986e3dfc1e2490590aa26d462e8d77195d1dbe516914113391a8e09980f90b6f3d1449c45b388f204941ed83a3074a003c41485e1081d0d1647788ed02f10a762be85370a4e404c29985390ede0a745278a3d0b6216d42db85b302ce2044445890503ce3bbc15b82610016036c06780dd0826439c0d083450d46029c9b189230da61b8c4128fca920b059c48284ab1dde0adc3e2826101b6340c08c49058836104c46f88b1234a351c08c481182ce37f420d84131162469415a86a31246208c1db45b38afa03dc2d99375279a33a46fe841b11be44a49e745b38afa079c2d98dfd066e41ac2be841b08263bbc9f193631a6246922d9c0f711164ff49ff429d8a72404c29385370afa16cc14e82c5159e079c11c90191db21e2c03581a301ee063c55c8af104de08f4a01429d8b661dbc29c8537053a109c21685ad234603dc9ba9132853b1dbc29c85b3202614dc2be8c9901ee20442d7829d095612bc14c84130712363c9ba838506fe01ac177818f20a20efa14ec53720261dbc29c8c9901ee20442d785b30a66149c2be829d120a468c89949059bfa324a14ed3751bfa0a7444483b7070a0dfc412806b0da2211c0c7816d1572104c7bf8a24853b4f14482816d081a4de414e83b3116a3ac2482c41b11be22c408c91a51e55204664c857d102216e448284a309424fe264cc57d02ce0b243c5849f0942106c2098eef116246922d9c76f0a7214cc80985270a6e15f42d984a103ea079c25584af0dca1b9c37e878b01ee326421388110532104c20d88b1144a2ccc7a08eb9031d326607b81cd0e76468c042907b1a022ae455d8f411efe35741da8e7f187e086c26989191932342c51282a90839289651283b29933223431588df124224cc3d188bf281928961c480d101be0f1446886748f1715f421682c90b7116ce29c90130a4e15f42d98167085a0b2477794130b7116ce3b78539202614dc2be8c990b6616bc162878b053a1c9437286ff199e37f42588413083622c44f48a24999f1f1407b873b199d1e2e64c82c50b5e16cc3b785390a6e03dc80985270afa1e2c15c826101b6104c6fe84ad23464dbc9f6478b8e7604cc0bc816d281237f425887290f1624644c5808728231f4c697478b8f16502e3688384a81303dc8d1940913164dd64459374a81312c42088a32993314e4293857d2812404c408876f0a7214dc07b873b0f8a3264667c0852045326639286e50f8a1dac66787788edf14e480985270a6e2954a0587f5208e1fcc4769411282a03dc64c8c8d0ee244a43b75415859a15f40b3842d1dde356ca09c261093e036c2094c99a8160b3452a94110fea1fcc47690470dce1f1429b90131022121429c85270afa03dca098c991f522b3a64cd137186a35546208541186e3dfc07b88ed059a356c64c823900d60624099813f02723bbc13081d50d7e23443d383c507920bd495285032309504ea058a55208e149c6bd93e0a823502c3f990470fea404c52a82cd102214e429b857d0942079c2578d5b085a03dc83d8f41187e44dc3b2940f92b22702a05c5372026295416688110a7215f4a0581cd0942079c6ad842d103203dc042873b20f62aec6ae821b09a61d92a06d38d1796416e58b905aa8170b3429c85270afa502615b82b302da0982408c4271021501e1138818a80b06f41109403a4ce3bbaa00c16d001d4ffe9bc8eeea7fb08f44459379056e4ff43e2921d199e1ddc11c8ed900d6068c0c78ab915e209ba9fec8ed264e3e9c0358238a6f304cc0bc88ed1e8d4dd62698759010a41ec857937526f22aec38d878d092a01347908d5d27f71bd410e53f98afa3ea49ba88df0f8a40949fbc179056d468e07b808520f63d0461f87af27e24fd49fb8ce7252e468a9fbc8e710ea3e9a9fac8cb27e7220449c53f191c222fc49a51a381ee021481187410e9a468a9f7c4ad10d61cbc49253ed937e28cc4ab8cf8a7d70b343f982b4a7d31b5c3f98818a7cf238445f89329e2b12540268f149de3086c74e8495009a3bc29f2c71b1e411b0639786c0a7c71cbc39b82b68eeb1dd49f0c9591b094f7e6c3886f12ae20a29eec6e527b71dd44ac8d86a7b3062c0c7803f02b201e49ebca7315614f56360899c99d31f4c4768f3102322fec5fa887d10e215046bb818b031e4b6449a803f00f2338467453d390e233a29e8c4d326f14f3e3d98e14a79b04cc0bc818b0fa636845fa8f30a78b104c20a813311be3d1a9b7c2c50afa4dbc44588df215e0c7420a53b580da01e467053ad8c2218e29bdc4131f56439a9bcc0850eb2063c10d8d5d15754dd604287592045469606d91a4a15f134c042836b215e063a9b8c9230d454dbe16282c9010a222c7d382c8a6db098415c530d80d60e02779c8891de54bf6099892108354a8644780890c594a5e3e487cf179549ae2048380a4cf05b4871525b82de) (ReplayFast.packedGroup 6 0x11ec0f2800f03ce12cc806845f04ba0ad48238707265a296c7b3532d897a13247e54af58116022407584b306c60d749968af508c2132452d8a690d761b1ca0f9425894e383aa0fc2db0b7210b421c88f111a224cc61b8f7f0792040457793cd895e363a996c08b011203ac16d806b096608ec1b18357090a121c25e8a5b08f6117c2938e410a2216e421684450d76233c0a988f11266378c1fc50f7a2260f2257ac08b011203ac16d806b096608ec23d808b011203ac16d806b096608ec1ab835d00ee020c57a81c121ee1b9257ac2db096608ec0e586e3282e2bd2627c7430bda25cc5a84af585b6295440c8a690d761b1c4018c4f085a10e40a9931311e2234408083c925da0fd2075c089011612cc26793cd01d62bd49969417149a3a32a0bc7bd0d8d3f2e0f381e51f95097e007825f03c94ff60f486e4a36f46dc1e4532d811601ac3bf80891a461b1c3de877f26594fb60f786e4a65b374c39886e4a1fb411c3de8dd3949a2062645c55d0ab6059a57ac08b279a01ac25984cf098212d403b808327d903ae9e684c1099e12d403b8083011601ac25993ed282e4cb426084cf096a0d8c1ab835d011201dc041808b00d61ecc3d787a321fa03ac08f94231d8223c449b8c41187e2a446b58af3224229fc72d839702960fd2579c73d0f9a2022075cc8b262603ac57a8b4b168a06cc5e58b6703721cf41378af315e235dc5b98bf1126e167c4048a0b0add2bd61c885031ba6167c57a826e81d703ac1dd8ce112722d2c62085031b31322e9fe8c531696322c0758ec11ba2001c56a8be7155e077439e87cd0bda20245fd8bf517de365c7498b510b3e15342a881550d2a21544c04c8b877e507c5978f7f04de39fc61b8e4f037224dc49c93f50e7a2b0c564889719162e0c2e98624a7fb06cc67081b901d6507c13750fd8f461ebc3d9826b27fa50941df8b2f1efe39fc5b98c370b3e24dc49c93f50a0a225c5a5864b170a2f2c70385d30e7a43f2a12c11f28463b04478893718822a441f983f50a0a02fc2c4541f95e62cc41df811f283e508e2118e6ca8432334760541f95e62bc46bb8b73126e24e42cf889711e223ac2a68ec10c9623247035077821641da759c59f11e23acaa0bd3cd0982133c25a80770106022c03584b3282d50765258e8ca6b3343c11c870126b1506e295845ea833079c711541782461ecc9f65395822a09fc0de8d111c62079c15841159eda04549ca532d896601ac045808300ee12d426784c1279a0d8c99693eda7da5056a0186e4a6270e2c989541392ae27eaa04c5ed0d1d500e0e0877904754ffe92a8a2ca7fb14240628902a7f315640a98292976b2ed41e153ed8eda08e411d90f783da07bc87b53cd898212d41b1808900ee020c04582cf05860b74996d32d278b1ecc09153798a022d2a9bacad7179607843e58290a65b1ebc3d1932d1c9e06e43e8873d158620246ea8bfb0a9e3662996c7a30f5e1ed43d98c4b265a153c5a5864b19c22f2c5ff87d10e7a20245f88bfb17ea2bc45818d771d5a09bc49b893901d602dc44b88dd051e20dc38f8624a65b312c3d187af0b3e2dcc5b88b7915e238146b5826f265a3b4c3e8936f8e7a2022996c291051a1f44894c0b719b92bd657a8b78a2371f5c3ea890ea1fb215c31250f7837e06f47e5c45f001e140405a89029a63350c0ad811d1a6249640df86b09a63095c77789f7843e1ac21f1c78d0de21b821dccf6b0e7e09ee3cf86e08223038c688852d04ee09f429c86c904f60ee41f189f71b8e3b64763806b1dc6073425381e7095612bc0688111031e351c55b8da11e8238145bb8c3f1a623f2c51c90f7083a28cc0a085590f8a0a5287bc90f19a2050c3ea82949f9723446b9893511be1072698ca3b10321f143f88143052a156420e84131222113c36b80aa93ef3444296827704fa14e4364827b07720f8c29f80e30e7634c425381e7095e07ac6a589f723763232795c889195d27de39d8c8d210e1b943b586e70ef2439c5fd8c4110121f143e587d11e563f2c37089f700e201f45198a7f121e24844689052a1cf15046cb818f03163dd4038807d20d704d46e84fcb831e3d0461f8c8d1e5627dc372876b14661de487b8cd105493cae51a8d4911be28e475cc8d1126934c66878d311919351e2ae82a49a633b8c035873b01c6063c6d08b771a62351c8dd806b031e36845bb873b21fa168c6b990d1099e24846fe911b0856106a6a3c06b01c634d62a582a49a633bbc6398f9b24b10f8e07184b31632127c25184a109c212741f181330c0f4c0c2d143e381c63bbc1f18efb0b322ddc6d0902087c7038c1f1860701a2003c1d98029116208cc20d844f1a6228e46804d318e7648fc8dd877c8c0f1074209844f12263e4448843e3801200340968123089e104c20d88b107650ee6688848504f61b2429c827d04ee14b408481151eda04746a181eb0466343c2598b19093e128c270849d07720f8c303888b199f24dc482cf651881181e4cf8c9908623354849841287c71cec01e80e3199e3bec0348eef0b362dcc5b88b751efe36041da8a3107c6054c0a38607111e26dc9968ce305e64a941c583f3078a23147a643e38b362dd451883b516e236045b98f7f0e762414303888f07ee26dc1c5838d19c60f8c80f4ccf81c604cc718815f120b156439d859b16e62dc45ba8b791efe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c5287dcce71c0e192c120829304de1f6c3f090faa9670b1ca58c7f5103147162f791c4a20344044044d758eae022c269821d1aea2022094c241025152be38c88551da952b63eb87d5124152ae15d94a9a7fa0adaa53c0f90a6952960b78f2ca94713342d08b771b425192a50c9730e362852a4fcdc71c45523ea4781229faf11045298fd6a93b192406483c2a60b15649824053839e01cc190814d00a5526e5e58c6ca827292ca09549981f61b22a4bc2bb04fd5256215949386760e02a48c2c104fd523e07d92c4a91b13342d1548b94622dd2143c21b050e063296ad2d5290d5226260859ca90f00247b681bd059e09faa42c79f17cd520e0c5818d01d201bc6e854819b8e3442a3fc1d103a638065a28e00a8f301dc85454778d1a1a4c0258600a86f444ca3c932d1472157469d8b791ad61f5ca3b9437101151f663689dca8f351e4091547b96964a9467080ff079151de091947728f31ec452554778246444c267932d147215743eb85a116e22ddc5bc8e051b4235aca398f6b0f561e7c39f8be70dc241ac14a818b031a01040748a7ea8eb03a4670547380f603d40c75471929226da8b1c4f322c551be27a9162a8db37f41c2546b928251a636a8912a8cf03ec29a5465810a0d72839c4bb20e5518e52384412149518689e8aeea8bf2b540f04ddd818a14246ee545d815608e21abc56906ad41ae09d906aa8b32fec2a0945897af2d1c5eb545b9b4251667ac86b4a8af1b6c2de8da4a8ab2c9c1cf54538eaa4a82a28c5c10c59513e0ed8c4ea667090c11f80f914da2f9c9998dd0a89b01c40c3544b88fe072a2f4c039108e17a2a24c86d00ce1842a23c06b070d51167258694a887255c797544184820a32608cc111b1d50fe4878940a87b1d5c35a543b874a3a0a433c075214100c611d8239019a00c443354398d1218aa5e9c9cb118218fc4798bd2a86f1d54367542f91f64ae2996c7b102453dbe3ac8f6f1e61444e8208122a13713d48e09012a0af234c4608820a0831ec466fc7b30a712f2616a904095eb13dc76c823b00ae507c25381fd08fa415a357c2db09ee16e21aec14103190d5e2b18b4a820710ec52386ae81d703ac57a810306ae048c3d88a5286af040c57a80eb06c60d5c1ae808900ee020c66f8bc9087250cc61b8c41186a3dfc5488d55213628f452188cf097a1324a17509b91de426c88984c926260fcc1fa85610c9637440a580b728723b02889ca4f286e233c1e0838d082e1ed43d88dd89793337c0818af50116022407582db06c60d5c041806b265a06840999113126e378c6208c351522392c1fa943b149e290c2b581690fa61a4c34a80c9179150ee66f8357222601ac045808901d60b6c99681a102662bd41b1893718822a441fa8de3090e01dc04184c926263f9a889c08906c603ac57a810319be0d7403b808311de23c451e8a431d8212f426488cd1fce24e4889942ea84324dc49c88f128414cb666f808b011203ac1b1835d00d612cc996543991a20f0aa1bca4f2863233c1e4532d81c60b6ca14932d286630dc7bf83c911a2233c08681eb20254cb616d932d1c81337e045808901d60d741b18af50206337c7f3542b8f6a14da996c117021650a40f5800e99bf10b416d806b19be43dc36988d102d624e40d08c3701c6482287bc42d05b604740d08e6d133e05740de8cda99bf43dc49b8c3f1ad61ed4527829d0eaa337a87bd0f724571ecc76050f78f6a23b451e509b890e123473c83f31cb250c450a50819196339a7e7c459094e3f3a081c08b011203ac16d84b321ee040c2169080820743dc259808901d6022c16d942b265a426c57a836306ba01dc041810324563b02a1ac63b01c150c606087d7000e2abc0ab542fa6260f02915c8d115ea03ac1ae8d2d186e3dfca17410385b64cb43699433186e3dfc29c88cf07920f041c68102a1ef0224075808b2856426c57a836306ae01dc04190f71d821ed4915942785b6509a915c4b305b64cb4a198c41186a2a44725935f11e21f540a9922aa1ef12cc04480eb01160b6ca15932d21360d74468810121ee34b2a15c089096601ac045835706c603ac57a909b2856065c21c82db04721cec68785a508f650c4577901308be233c28a89391dde30fc6b58cdea86301ac259808b011203ac1ab8363213650ac2d28197087210b41b1808928623dfc61b9433927224dc46888f11d8150c622e808b011203ac16d84b300d608e439d8d0f0e022bd41b1835d010650c4a178ec0a86323c423d8937186a30fc7258d6b2862072c66f800b1fa950c629c8275119e3bbc1e087d502a60e345e48694a85f23441e48101285950ae16d8d0f0b7250a423d854b0a2206846e0845f026615dc4778de387f2378c49b509b95ea022c04480eb05b601ac2598123088a16e428886bd2856343c11c94290e0211ec0d0900d08be15dc8ba909b285b1ec429c542b89660b6ca0f85330f6a14c2a14cd0f04721c0423d8031039609f257ac0eb09662bd4045806b01120b6c99d4af58116323457a5427885a43a2a12c7b719b94cb621c852f283d2bd6045808901d60b6c1b1835d00d612cc11d8af5037a070c996941f085a111421c86bb0d8e23c4468810121ee24caa0fd4250b714cb6045808901d60b6c03584b304762bd40de941714a92bd6045808901d60b6c03584b3047601dc0418af51c62) (ReplayFast.packedGroup 6 0x8bc29b80531e9e1afaa87c3f707f20e745928bf9065e29caa86c7e303a6542e50a92b30529542650a9507990a35dc49a550580da3742a81c7a904d61eeca80cbc30519510649a88bb17f220845928a7f028201b40e7818d1c262adc1ce8e05288153d658883329e9f050409184331e9e296c52488890ad623bc6f18937063a31042a0835d00d6021c83652e1861a00f40564f4f8a6e1ab42198e4109b63d3c70c806b010e0b7c2dc8fcf094a0c341be4f4f82461ab44788ab71e8238146c08e4b187e32547a792e1203722ec49a4f4f9c82136c34d8815227932564448ea280a703e4091822f01e203dc0728c951116406ca7a950100a63d3c042893728ca49244758abb076a53a27a7c123111654042698085084215fca7b8abb076a0dac18e8f4f126e492446f88e9104241fc20d8a7f074600f40bd4f4f810a134c1b5831d084215fc4908a491e9d014e2698085149231042a08b231c320dac18e8053084215fc4908f4f9a3241fc54483a513cd014e269808518822b945cc85411c322c8c1b586ab06da30fc7a7805306461ea461255019492048c3569311028623c449b8c410a82106435f54ff9796314c4c254f581f2048c45d822f192a222ca7a89311882150435686bf29fb022470c54f58246238c356501ba03631042a080f9045e53d4a7b54fb94fe53e63d486e0a9ef386435654f581f208bc04486bea9e722ec4708930a9e3074c14754ef876a28c41b5937d135d406e07c8c95045e53ba6a9c2df1c8214bc2d88d5303de406aa77c123226e1ab2a76ce7f1f4b18a431586eb0ba5325607c8123045e325435f888d01121ab44768fa51c31325611780f7192a53ae3b28a5b182153a65aa8f4d160a53225e2c8bb1d3d1bb637686eb1789539e0c694e59e8624e2a71c07118cd4c361f883f911460e72733cb03188120f641e8308996f048c174c8f10d5908be11782e9028232dc2ac859f16e238141358292996f03dca1542e981ee1ed429b94e311be1ed411780f9024603c407b80e505d2050c09d94d10ffe105c2ae882b1856167c5b88b771aaa35dc509893511322372174c2e90aba167c5bc8b0104d608c2174d4e31cce03dc3da841f01c614ac29e845f1bfa08bc67c830f07b60e8c65b930d05d1538e07b87b50a7a08bc078853729c6152c684859f23762dc470287af04d61e8c118829120d61c4c5f354e381ee399c3da8537083e14ac1178e7508be04cc6fe8415074632dc1c284e325a21382174c2e9045e06346978ab71b4209ac39d8e0516ee0a3c2d181cd0966082411c4cb780d634e465b86d0a1ab21440228e9e8bfb17f486a54e1883e0dfaa6fcdfd1c8112461498491051d5376186837d29b3101c1ed4e678f6a399aa64c36b06d2118c18452499102231c49c5241931628b2733c0f71cce14dc0a1822f01f203c4072924914fe532457f8e051d262fbc40487a322421c3c92054c981e203949248a7f028608bc8908ce12991532e26085a2a99309ac149828f0922153c3898b4b101213046db5249828608bc0378e1921a22adc6d0826b1c0a2ddc149828f0b46075c2a78713098247a2733d4c901f2385407c8123045e03c407b80e5111a02249248e67027606346978ab715763d043d7826b0f461cf47028e7f187e0a3c5f38939009e2ffc44b94cb11b9399e0918089111a492420b8a7314fe30ac61894d717f62fd42a08d7706ba24e444b8e6711b9535e3938808a99303e4091822f01e20394a6488ed11c2239ca6d94d70276385453f888d10422aae890873d10122fd46bb8ead155624e2a65c8370c51532607c8123045e03c407294d90286535c044806f14fe532449b9101188209ac8908b030e260a3aa64c0f101ca001c5c58a7f028603e4091822f01ee21d444094cb104224d444c94c91c963a4c5f78c851ed628343889120a9b303e4a6c94d729b7022470a54d981f2048c11780f1030638544469248a9af03dc0c68ab704d638141188536a9ab262ca0d53dd946e4f72a69c919299d53460a181411241533e4ab8d86a99b03dc29b54cb988230d45818e4b0d2a180438f826b051d532634a8693298f226c8a586df082e001c6158b8b11ba531640d8600a97f0a4c24881e0a49324dc8808c410e921cf43d1854117ce41ac0c6422f81f2048c07880f701ca1f543e887d72492237ca569107028220ac1178e15111a0224a5f818d0d562adc55d8d81076a0fe41b4836b090e157c23183091612192a117c7d51c2a048ca5688df0fa208bc4448937188215049d88cc6845f1f543eb9107295a05043e8822f0ab253146d8422f861e10cc75a84f514860e1c172837f045e3e12924c80701f252f43e880f101ca4924a62c071198d530e2478332a49303e4a5e80f101ca4924a6194c48d57217c02886aaa98b1f5c3e887cb0f8a03c407b80e50f5e1ed4135912117ce28dc53f906b0a7a013c0c68ab71c0a0a342a58a331d62262c4f0845ea9871f5c3e887cb0f5e048c5f3906b031a2aec73f8a3122625306091888917ce2f2c5c18dd118a6174c2fb883b1959492607c80f1297a1f443e587af17ce2e0c8359248a97f022444687d10f960d7455d8f411cfe30fc314862b0e922f2c49c8937106e4492a5ec7d51c2952ee47687e50d2952e626784cd0efd52de0a190d29c9f0a3413787b91da6000472754b5917e238c49953159196)) (q (ReplayFast.packedGroup 6 0x3dc8e481330286050448f841f06763bfc1d08ccd1f2e0e141bf845f061a263c02d80aca39303e4091888d03062b8c02980f707aa152c2ae8559123a107c606c33b181a4aac20a4c0d883e0cec1bf830d1b62152c2ae891d18193b0e07c8123111a060c5718053045e03dc07184f91d8647246d88559083e472419d837f1b6215740fb51c98266050c0a0891f083e0cec77f927907093b0e07c8123111a2b8c27c887f10e6060c029822f01e203dc07280e31d860f5409d814114fe107c8458821112a20a418792e707460f6a761c55d0ab207dc20f927b070d0f566d8805283072b8c07c812300a603c407b80e500d6060c8d08873111a21fc043807109f229fc6708821112a0f54414830f196a0e1c18e8ec3083d0f5627c812323920e141ea8cb4a6a3167c91acd651269472618e833b1d8715648928ec2a34308bc07c86be9e9f226c779d3a50c8d3b3e20b8a9b011d354e684841493cb279445c4ae380a603e411780e301ca03dc0788ae30d7d30ae2a785550c95307e3f28fb697ff358c5cd4ae38246222457184d1010e1d6c6a98b9f1882318489c862b126e24e4665883710ae225c8e44ae3824622245718c1f1aa62e7c62089371272225c615813b031a36845bb8f7517fe237441b86290be21ab2615c8970246222420b80071ba230ac5688b8b11ba206c41b862922621d3c3a1860317ce050c70c868504862adc70294bf051d354e2a08d97031a315e8358f74983f2b8c0388dd1183e48d46204c1f811201ac0918889183e2d740fb8e370d59307e0918bf79d461ab25aec41f0a7a14ac22f8dfd09c20df2571c123111215c45718b5d17ee107c60f806b07b6144c7b98546983f048c444857117ee107c5718b5d183e2ddc7ba906b1ba2063401e8f41187e24e446388bb07b6381c28983a3074a212c2a38d39001e20a423d85e10075307e6d094f697ef22242678b9b01122dd45bb83b51b4235dc1b58419249224dc49c885902762f125aec12311120bbc0fb84cf173602245fb41f7991a07da571c55d1c1a2ddc6bb8937127253cc47388c719ce338409d80711b6107de20f830d06160c3c6848cf90bfa003c1d181f7082a307c6fe837106e61b8c382899583fa08da2fecd0919f239d420f92cb074a0e84414845f132a138489a4571828215642cf8db116ee01c46bb8ce109ab24dc49c88c7224907de185830f1a1233e473a80d90ce9014e11780f901e203dc07280e30a6e014c2198f4f2a2207dc2b884f31de62d7426a873b211617f43718d528bfb08bc07c80e301ee14dc0298f4f0ae21afca8880e501e207dc7798b5d09aa1d0c3a7873b0866537c16f85a923420f3c2098133061e10543ff830d02462bf4524800f01b219d42dd8c1f0e0a4d4403585fd0be253ea2fed513297513568d08e41149214dc26a81ef03d6537c16f85a902461afc2198afd149214dc187830d079e003c20a841301b2237c3ff813310262b8c33a8a7f183e1b9c382935100d65454a7c44d598ae16a4091843329be2bf426a8c6118ba46845818e931aee0c3c1e784150826237c3ff8133125e1f94a5d8fb7118e22ec81d85fc98af16a4091843329be2bf40e684d518ba315c7498d771aaa468418783cf082a104c46f87ff026624bc3f294bb1f6e231c45d804f1d9d468627994df2a3113562798e410b521214258896f135a26d44a484d49de703e407b822f0a6e1afca888ef30e8617ea779c0e501e2338407c822f03ee2924a888ae382761ab43f28ae295fb222495e4ae382461ab435f88ed0be222240388a8a8bf71ea43dd8bca8ae308bc0fb8a492a2203e407880e52a0625cc3f1874703a615c4670813b00da2b8c57e8295051e15a4133952315b617ec5a84ae396a617ee2fd86ac8ae3540c0e995110e8e08bc0fb8a490fc625cc07b85370ae22bf45808d5d190e2b8c136821695c7132ca908357234115c6a8181d32a221d1c11781f714921f8c07c812301ee14dc0298f4f29be10cc135826d051e0a4409981430306152c2b183570ae2303c20995211292139c3ff83a315c60c3c779550381ee14dc3dd9502aa4312fc2658b4aaa07548411781f7149203e409180f70a6e544402980f101ca1ea4135826d17862f2c5f38b0b20d63744a81828f00da15a4502856306ae3ce4265821315ba353c55189f3118e0c12a90c0f70a6e03c407287bb2a4204eca7d552181f208bca905523842a460c0e78c4aaa432bfc6d0818d219f021c35f41f781f2038c07b822f0a6e54440298f4f29be10cc8a29311219e07dc41383a507b639042d785a70826105445795210dc619d460f86beaa43266c258951fa26a07e20fbc0f70a6e014c7a791450b5e03dc0fb8e40a423073c14a41f781ee03e4117853700a63d3c90881f6aa3717c4545499990fa24ba0fbd4df262215dc414951b133212c40fb86bf2622537c219951f082610543ff817b03fe0e12a8fd4df086637ca908c0f70a6e014c7a794df08664842a8ec94723d643e2a8dce41086654641e7841510c63efc0fc84b0aa3310cc1bf50cfa9be14dc867914529be10cc18785af06fd545e6f78690aa2b1f842f68a8aa19f15fc2198cf9151210541d2882913ce433c72055119e9e03dc11780f90a6e014ca8855139bde18a2a88ca5b262213d4a6f84330d7e0dfc1c2830b061a02b47ee8055079e104a7a7c0f901ee) (ReplayFast.packedGroup 6 0xd7407480fb239601ac102881b103e543c2808ccd0b3210cc1c246dd900619240e881cf11de05042b5861f18822a441fc83f7186a392c2a09007031602eca32835d2396021c42f94bb1c29192647781410ad6187c6208a9107ee2c0c2a08803200e0a3414a8509018a1f740a0818b06ba014c0368d8a8c3f200c803856b02825104a928edb2a52062c55b8e050f3a1924a7986dd051a0a543f1861e8dbb1ee45e1461f8ad60504477835b2882200ca94818b156e36041fb83f92a4a3b6c3ce86491c0a53cc4298abb1aba2ae46788f490dba38f444e88a90d6619b4043861f04d2085271ecce70f722f2a36ec87f0d65192647781410ad6062c55b8d8107f2214c1fb8e4b1c0a2ae4678900706b61b7471e87e30fba54c4a9a828d0a12094c5748aeb17f22e9446488310c9219b2a9ac853039e074467091cb2a6722046735531913a22a433686f1169e2f843e04e3d852614243c98e3c8dbb401c2b581410fca060c14988a90a121b72a97c1d313051e7647781410ad60d6ca94818b156e36041fc83f71aaa381476d952b0f3954b60438d468dbb214c14982951c7a073c0e981d10dba472c44092b0aa535104477856b028254a455b8d8107ee38bc60f552b8fca1ab2a94c35b2882014c401835d010e526435f4edba88223bc2b581411db60fdc59f8f410316039c60f4edb900615ac0a080c501763e3c5bb8aff051a54a42d082051db554a61c694410a6d549e74e862b16c22e2c301552591de24daa91cb61183a224aa20c80306b623bc49b8935105a233445d88cf28822adc867835ca883401c477856b028238146c083f707f2214c5b088211622542406294412a331254146550987f20fdc53f950f009a1424146544190a615ac0a0800514fa0ccc3f2888d1c294c1e4778935119e22ec49b882d200e15ac0a0805303162adc6c083f707f2214c673944114fa1f8c2fd48039006014c1ad856b02824c1c97482dea60f200c029856b02824ba427b835b14b6200c029877f0ad605040c58ab71c0a542498395118e0e3612983c4f714b61dfc9838ed8aa1b11640e38d6eaa13542476c847b203954261ad856b02824c1e0e682950f8a2062401c35b0ad6200c80388ef02824c1c2cf92e91b622dc45bb8d811aee0fdc1fc89350176010c46688cf1c914c1e169877f14b613dc29a88191b1e233c3e2896f2a11200e1ad88030d5a5264983853890070d6c169877f149a206440186e50a721cc4a86835d00d6400411c550d8ad636fa401c6e310051fae3f5928eaa1724d4a81cf43031153ee3ee8252a9f325bc50754f384861f7414953ff92e65432955c489092a084a803c35b11de15ac0a093a5156e3d047028d81187e0fdc1fc90070fca4aac1468935113a1254000893710a620b45b08b110666223435952aba00e1f9447781410ad64e9455b8d8107f20fdc7a08c3f00060d6c2848937126a214c416889d17f22c941ce88d10d59401e47781410ad64e9455b8d8107f20fdc7a08c3f1aaa3814001879d8f3a0a4a731c2430a711e762848a13126e24d4918879d114e20b47038bf918d62c944ed88cf07390d6e477856b02821f5c955923124f6398c1ad93a5156e36847a08e051aaa2fd461f9007052a28547b589370f261c4c37489a522094e960a0818b00260d72731c7d711de15ac0a08a7d07ee2cfc7a08b01031602e48034a7d8176031453e818a86b705042b588ef0fae4aac93d92311cc60c840038a7f15a24e941fb835b126e440462085411606519414a871303c10d6e1ad888106ba20847a0889d187e24d29d2cb3f1b023d0461a835d06b624da955c7d711de15ac0a08de307f22cfc59e8b011ad6321480382951ed628543c987130dd2269442784992209398e3eb88ef0ad60504918927b2396010c026835d1cc60a5293dc497092a542a918c85310ba24dc50a8d551869347628e80db04c507260e486e5191a34728d0cbbf0d293b0e5488bc09a3b07bc11c4cf380d2003a60fc0530d912cde3eb855d1782392c7498b031b2e30d45f78c8505260a542d08937101228543c9871309161ba442791049443288439c4ae38be217bc91841f793c207da117d13d08bd07de666845f131634a202dcd1d0dc9014e57180f90246014c11780f101ee0394071805b234207dc2ae86ad0c1b23b42b8cd67126d07de09186ad0ae218341ea853d1a12107c2958ccd08be37f44c5837f070a0c340fb8fbd0159183629e814307aa10646d08f4116ee30fc49b88df29aa3b0a2b8c6ad0286048c2b88b370c1a106460f8f4111c633ca306c60d181b33e448e8c07861e16ca306c41f0286290460685b3130e0cec603886f0c1a0e02606d2791a12107c18781f71052021c606454787b60e842a35279861613bc7cb85b2966f048c44a8827074a245c60f841f0b660c2c18685470a22145c73a92cb166e22e260fc143083236847a08b77187e24dc4748c1e9d8729049ff89e10eca348427489c0983f167c92485a30a9e155470384c10c950f562ac8d671d45016e07c822f00b61afa0c1c8ed183d016e0c1805300b605042ac83d480b703e407b805b1d86048c43f888d10e6060c571805301e2039407185b3061e20a444a8e0719ce338409d818d07aa36842a7855516ee192c8e4c4c30b4516ce20f83db074233341bf8dfd067216cc22f405b9d8603e4091888d15c6))) (q (q (ReplayFast.packedGroup 6 0x115c5a582d315d22b5c80c8239015e00f40f087930bda094c320868e9d7b03ec7c891129c7b157499f4303865638f41018089260e0c0c4834ad38b8216f480f8bcb26610c0e1958ebd024605042b58e3d0406022456980fb031a2adc7258d811c0a2ae47bf8abb0fca23fc5a08fb70d2a3d5c76d8293060639e4952863f0bda17bc5368e4f11ae41f275ec1411c7a080c044818d1b423af28d0c1a904293d4e26382f906d92b4e1958e3d0406022498389071c7a080c044832b024605040c68ab71c9636047028abb0ad61f9447f8f4916823edc34a82931c260c0c73c863d0c7e17b42848d05073a2c945698b4f08ae29cc0f081ad05ee03d45374edb91fe022407d81891c062ae455b85ef1efe360473c8da49c9f407c535882114de06c472d4da58a7223647824203865615ac0a082032226048c9748a7d81f6200e21b83828607050453e80e910060fda101c30304060cac2b58141120e1f9447f8e4f03162adc7028d810526369406283f69c9f23fc3f283031c7a080c038807d0656048c2b5814101d203ec6d28aff1c0a3a4c59e8b710a6a1a541fc85990bde12248e54da59c7a01c403e8dd115d62b5447f87e5010e0cac091856b02823d241498da504a61b7c31e81e11f6e12547a98bc09b4b115428481e107ee17b44b5d1a1167d0c0e71e820300e201f4195856b0282014c76d818b156e38146c08e4b06060a4c14a823f19c22c5c4b588ff0d2a0fe42f78495066525ae195944086071f9448342038656048c71e856b028225ac029818d15722adc55d8af11c0a360473f94f306061154229824127160a343f187e51c9e090409181cf26661ee45f38b8f28ae3694101826ea8af16fc6828cfd266323d4998533397224cca181c32b12d63b6c1818906a35f16fc46b866c860705042b5896b065638f40c68ab71c0a53cc6c087e511fe3d2414983f9060612548d754419db6241a8d7ce3d0282063455b8e4b1b0238142b587e511fe3d2434a83f9009e17bc19985ed235d4b0617f846b258150be177837e92d70cac4b59307120d4ffe2618598a6672f2c3a89456a60f0cac0a0818d1b422ddc2b5859f2225433e1468509219d341e429885f0c5125ae19581231c7a05040c68ab71c963604702856b0fca23fc7a48fb70d2a0a4c70983f90c8218f42f885ef0a1212544b543038246014c0c38ab71c961a542f685f1047e34142f78fb70c7e2aec73f8d5d15720744683930727fe18b43a88f0f26662f0c5e5830316954ffe091934b10661ee4999534b96c2307444853078eb63c0c8c18eb6a607338459452319a0e00547674e3d9c7a0cac76d8e08a33b1bdc37589ac9db70cac9e24e3d865638f488986b51db63e44803d49902453b6e195932c9c7b0cac7044c6781f64ba256dcac7137a138c4924aa9919a1f7646886c88f3b25cc3f18a148dbb25d424489b48bff1cec315432b8c3e23bc2b5814106560fdc6c08c352606222449b435b817a226c86a432b8dba187c1ad832b11121afa195c79d0dba401c477814106560e2c98194e3126e105c6208aa90a82062c0298106865723bc2b581411bc60cac3ce861f200e23bc2b5814118ce010c539800715d22b4449b8c41186a15045818d550316014c86794a123390cb60e0823a86571e7430f900711de38f41c5838f0bfe0cac196808509a63d3495a88cb076a30e4498432b828215ac477861f27fe401c438887d2a6a339c4108e1b19c201b41958e5b09963b6c64487dd15c22b6c6d08e05260d1f762658213043606bc4d28bcb0fba2852867c28d29f60a52196c5ff1c7a0e3c1c5879d0c3e23bc2b58141065a01b4026832f219e386c9188c410a822c0c983c185051a0a5402994faa4631b741ad8bf6a19f548467388cb1262310476dc54115ca2c0c76d8184865b17fc71e838f071605042b588ef0c3e4ffc3ce900719c231b4a9093071036217419690cf2462320c9818e7f010e1d6ca9352318fca48c2983ca7f19c24ffc8e58ce712ea49ec46587dd12621b8461c875326954c0e36e835b0d7d433e2b590ce865b233c19689311aee3172867d42f141e1f744ed45ff9c7a0e3c3ce88ef0ad605041fc8d81186a24dc47781410ad60fe459f8b011676187c9ff9007111221c443e8b6119ce2e2c670806d039e3d242ff8a8e9c7b433c0a08e3d1e8219240c54e3da19e38f461f93070a69433e0a0856b11de187c3ce86dd200e0d6c2688d3716e22dd45bb8e051b0235746d083f9219e06140298e49009a3b6e1468267042538f60a0856b0c3e307c29b93031a6d200e59f8f4103151e7605d81410f3a2adc0c546fb8df6085a196d52119ce0cb442e8b4b129226ba3cec0c90dba0d6c72581830d591b7630f900711de15ac0a086dd03162adc7a08e051b0230fc1fb83f9126e24d4438888b10fa22f44688b6110422c44a848005018a546419946dda00e23bc2b5814100a603a407d86dd0f3a24d46208c350a822c0c5488d5506ba0fe40218ce114e6001c5948ae915a20fdc40184550a1614245078a13051a1c640f04803873a229c5078a130e32125c3ee81e104a60a323cec0fb119a307a36ec0e90c3e401c477856b0dba34dc5bb8da11aee0d7449b893500da21c443e88bd1d3d1b7607d864980a614d230fd00711de15ac0a088030c3e31042a08a911b2e0fe418e8649039e074436e818b28ca) (ReplayFast.packedGroup 6 0x61a97ec92513853b7621394df0829345e10192fd1a2e233c3d08edd1ed61eb43a08be7216e2ae47a08f7f187e4fc449a893911ce558c70350b78316063c03c906a9dbb42dc21382030afe55a452185b905ca2bbc6fe898b1db9559eab38a2caad3080c97e8d17119e429c3d895651c29559e2bf907f0836035c45a83b2aacb222404394e4a16f080c97e8d1709ce1ed42924d17aaca13d427390b71e6215d44f08a3d0f8a345aab2d565216e3dac39d9554aacb109c84a82e50a714bf65fd8541031604ec09a8203031e01e453f806b17ea35dc5f88f7f084e4bf446790131bfa136c1c252fd926a24e442692fd2ac720cc1e452fd904211fe45183c48407080c16f82d10f6a14dc10182df222611fc16892fd084e40846d08f4117ea30fca9d95618f5e1e8caa252fd89e64bf45fd85412042063c035955fa2460e12aaec82112ea396aaadc39f295b2cac41052fd84060b7c889847f05a254eca56874b0f461ecc5e592fd29f6050c4768f591e8e3d0443e8871187e4fc467354fb8eaa385297ec20305be0b44889847f0f4652b43aa92bd0e9654ec97e91231e8230fcaa254ad88fe080c16f91132a760b447b5880925fa1e343d78ab91e823dfc61f9545295a53eaaacc8090e96555e3d18be6a9f713cc2bf912320fe106c1c480d7077e34e4a7d52fda0423d640c5857f22464bf2aa9c009001a04aa23fd5530a6e554c23f8303221a13ccaaaca4f084e448c649555384060b7c3da82d0aaa304cc2094b499b0a4e0c6c7447f84060b7c16887b514864434279847f1486361223fc9591779080e23f8b49040554fe886936a8407080c886953eaa93262c6a4553f89e6290c9b5cd8526d6363c4c58d6f0e0e1b925a4c47f04062d24091844128c61ef484a4acb860e2b2c0dc4b4988fe080c5a490211e8230fca9f9548aa9f323440c554d8e0a18e2aa5ca4910321f143f686951f6e1b942f885ef0bda1b9c67391c515ae40ec3cd94beaa93552449b89351112234435f5549996e23c4468893911121acaa9fc47f04062d2488990211b423d045fa8c3f2a76551caa287a12a7d551e3d787ad0a7155168788be7179654f446591251c0e550e4388936aa7b24e449a887d224954ee39f87d110112d2634d8a3d1fca292240bc133102d11fe23f8fe7169141b6213946d1c812d265a4847f20d954de46f8414a0db537c779c42720d92d26279847f1692295452484272a7a3f0403580ab1a72027c44480b5074616a429a8e411bfa3afc20988df026605c40c387e5156e3d047258c3f0f521a540c1892f0bde231c45d88cd1de53f068898a5c88ff109c23f81232226297483887bd21d111fe21384f32a6e16e423f953d14aa233ca238fc11efe30dc5998f41031604cca9d554188b254d2a9bc4f3084e11fca9e8fdd0aee404c23d8479119e54dca238339246d54f652d877f0b722bd423d8fdc88ff3f047bf8c37166635ac7a0842709e6062c0c78133028601aca9e9541119e24d446f847f0709550652790e8aa7b01ac213953b217e3dac3aa874b0e7e54f44688e14aa7f1e8c29c553d884e42fc9f889351272239c43e8ce717961e7c70a553b884e13cc46791531272237c57e847fa11637f423f8fdd08be54e62898e829f83109c2798fc10afe42542dc88cf2a72290a930c2ef070d3f0621384f31f8216e49308a5b14aa233ca9cc3c905de511c1c3553789e60df457e806b29c9498621384f31f8216e43eb926114be54a480985391bfa0df457e82ef07920efc46588bf071254dc8e18412a4c3109c2dc8a4f119e0f2417787b524c22bba7e0c5771f82233c80955378fae36847a08bf5187e202449b87a30f5e1cfc4738ed4aa6b422c23f552980d63e1c8114fc19fba15dc21384f31f8243a4527908b08fe511e03580ab1112539223fc38708fe48da7e0c42709e63f041e482ef288e3f7421384f30f6a54a4a98c0ab070d5396a72818eaa53063c7a08c3f185e24e4444847d1ecd546621385771bfa33ac2095509884e2bbc6fe83c929f70bbc1be54e38286540c71b54b791c2339a0e4c23b037e07040de81c915dd5106a208534a8af001c6708b8b19ce18044a289730e1e26b2a27c0f500f60622a20c0fb03123a3c03d806f000e33845c583570f3a28544b88600a703297471ec8ed12690ee67a1893486c338f41b088d101f648340c59473206204d409d808919c229fc9998c3f1ad60ee43d880890d650ee63598a4f0f560ee2999c93927e24fd4998c87519cd48367a08c3f1272222c52d87b1149d41f633686f10ba10d862ae88d101f6167c6a38b7316ee3dfc6bb83c906c232ba76dc88b1b7634ea71ece3d2226241a71ec6b501f638f275ed07d1d7a1f940a180fb06063b6c2178e090112062455c8ab71efe392c983933119ce381c9068e8f0c961edc3d287bd1796513c821520d81f63b6c1818ebd1c12050c044818915723dfc9838ab71c964cc470387e526660bc4906864aa66703ec0a1808903122ae47bf9307085e48a45fc8b2501f6050c0448189156e392c55c8f7f1f6e19041cf83bea6631f94479863f1f6d4c1e17a88d7079141f675e87e5028603ec47c8e091e9302249c04edb9d7a38240a187e50aba03ec0c58ab71c0a3d246d08b771db61662537c2f30b8229ba76dc1cd028603ec0c58ab71c0a0a4c72584b3098212d426694b9296e)) (q (ReplayFast.packedGroup 6 0x2bbc29a84852b62068403580a71a86223418b8efd11620c741b4836b05e2135c5ac919b168922c6258841b0826263c45889229dfb15ac0a98e591dfa0fe218bc48511da087c0f784ab04fe036c37284130dce15ac18b8e58ab630b6c0cc95b083d70b6c64e81a128521ed40f555b1a85207ae57781eb1ed956be2ca8a5b149e56b63d88ec0ab5716a42ca519582a623bc49a8c41186a2c0c5488e4b1aaa0a5c1fc8b4129761a4c50a80c70f360c8c38e9194ab53018c1a681fd104621ac3718fbaab4f223449b4595a21a165218bc88d02a6563c18b8de2ab4b223488045958d5e3f7427b85111b8216542548d8eab4707040df92592955457e18f832322bd56864aa8bcb188d567e3fd93dca7b728dc9ed422f938e08ba8e9c35f08c6474a75bc5551d6d5676488959b88563fcaaccc63f11ee1a4a4c6c98d0eda363aacbc5530b3212241fc559586420fd292ec4b524b9564e308806100ca0ae2960cd9709d14a6629e941aa1932d541c98dd49e4743cc3254ea5810e40c4752862a8dfb12dc325440f946e103c791840f146e34cc4df440f946e103c37e8d86922b277c48a8a2c82270e8c08983daa163432420a4f198eae55ea37eca3713f6278468a440f946e3c64394898b130e4b0441489fb0dca278437e840f08bd3c6651b90b1146e1cecac981230eca246494c92770b462ddc5bc8d771ad624dc40488df1e3149de4469276ab270f6451b85271af626faac8c6b91665563e47885ed0f9a1a526c8c2f11b21563618f84bb1b2641caac5c36907e60bcc989558181ce0f0a6c8c4c71fee36441b6557b927235366a688088aeb27842ba8a2caae72234045875716ea2ddc5bc8d5d076a39fc6bb8d6b04360db41b5862b126e24e4404804d1072225c3429526a583277c4fd4fcb91e2146671d8808854f021c044806b054e1464279825e8ff3118c9604519854e021c035851904bf560cabf82c7191a1b9411d8239038a079c12f825d08bd1a9e4348a348a33241c04382a70112138422f82592ae6021c04484f9054e138422f85210a3212cc3fc86a70fe60b1c038807d026604dc15b8ce12af623bc1f791251d52168451d8b77118e35dca9e42a78ff21fcc04382c70112241c1538fcb096613cc27c88892ae604cc15a854b24b255f62d088ef2b0155e66bb8936aae7021c04484f309663674abc4fcbaae6021c163806b1f9608ea517c55b11de15c2153c087191a01ac043958d120e1a9c3f982c701122064356958b03ce117cabe81e503ce05bc2ee82a716be06f425984f309f2525c4448d111c46145c01a8a611e5628d461c896f0dca28c451789aeab1b1fcc16381e90ece562e158939d0bb956262629312ab0f0b1c52e84f3201a561622085b8aaf31ab48f2c0f903153f2e04382c700d655fc19680870ff21fcc163807100fa3f2c483957911121ab407c95731032295451d88ef126e47946204fcb810e323403580872afe1fe4163823903ce117c37287f3058e07142ee82b5120e496447795848d4f1fcc04382c700d6237c353957f1f9632343728239047607140f381e50bba117c007825d056a56167d88d650a96167c2b95583aafe0b1c196cc8d065a1b927e5c0870fe60b1cac181e708be55e47e58526aaf337946e94fcb810e0b1c3f9806b0d4e55fc48395830ff2237c038807d111224dc6208d9724be3234372823b10320714abc84c51f95560e04382c700d61a9c99d55819aca24daabfc2c703d21d9c11c46a78112021c270845f0d4e1fcc04382c723b2089c11087f9010e022427984f911be0b1c035957b046555f628882b4aaf712cc3f9957b0b462ddc6bb8fb0aaf712cc16394072af328ec528855b111255de49b95759aca16823fcc7f3010e0b1c044806b02f255d463987f9056e0ad40f381e508be39ec28e800f191a1b940e2823b096613cc27c957711be244c4448cceaaef3a0c1ba841caaeb021c163808900d613b4aba847b1a1d55d604381e9011213b4163806b2ae6304c11d5573810e3232ab8c23b0472070c90f51db98e60adc15a81e723b555b625c929ea90b4c940798dd0a64b062c0c7803f264947763aa88e711c2477440487af252e282c673859f1aca55ba8eec8e711c22fec5fa8d971aee4774ab78e06a3af06fc0e08c73243a52aa7c6c7d706062fec5fa85411aee4fc49ba956f19ce3e348eb80f7027644740c6855d00de01b4213907114be14e28ebcf8d01e6475a9bac8e72a85447658185410276063402082949f1b44747c6818b031e080c01f813500f633827c6c55d1b363e32840c8e7126d3e366a3855d223a1f5c7b5953b0e9652147c6818b1aee00fc9f8956d0b422dc47028d5521022f2c9ba8a1511ce339cab7c8cb10fa24e29bad3f1134a3c444658938a1034fc43a587d70f221e4c5098a1111ce26944ba893926ea4202ab6cf8d1aee4fc42ae84b91356269c49c89371196239c6738ad7179607843c8879314224acc14854858aba36fa68bc30311a252140c794e51b42222c5fa8d171ed615744d58f08a90b2344ab6888b00f624e46208c3f0a8235ac0c58f6b2a7641ac3a59484aadb23441818d172ada2fec6208f6b2a7632bc9f889350e961e7c426887d1da955b62ae8d98a23b1f5c181911d1e62345c5fd855d1b2e34daab5d1131c1143b681d90ed051d55a6506897112e61802ab1c13b00da) (q (ReplayFast.packedGroup 6 0x3cc2b00d10d16bd57fe58695fd860e0f02afdc307079157e663795f7928a57d64f995f38f222772af8d1cb07e14cd61fc8d81266957be3ad918eabdb278c4fd514990fe452287cc123127224dc41a88eb224a2e145c890f9195557ae2718e22abd32fa451887191369579e4ac840eabcb43c43d787a317ce2f2c87989371272232c89255dd91125772af1d0f317cd57860cd82c2abbf4a5c40455dd8eaa4402aedc7d7220157664678d671261575e028804b07f14b269648c40abab22242688cceaba70c8c1b3522587f20fdc1919224aba3456462055cf8b3e571c5bb4ac1919e2b02ae6c3352b972a0441055c99aca24c2ae3cd772b4d57168798936ab87255c20755c188520e02adfc9370c4a56f635c8c3eab771334a468d5f9abe08726acc88b09a6356449855b9914e2772824c875209136560e78d94ab6f0bd41e055b597964492ad9cbcb18a556c616a8cda98b3316450a53c199ce381c5e58c51278156be186943309c2388aa19cd0f246e12ac1be527b884605ac0d04e9796322702084cd43193a026c0cd8e970d92233476087d5021232fc711834f09ca262c88689c29d2f066c46788d1146e47d4688840f1d82255c3ea810913f2162c67c8a2c8213026c0538d4302123274446819b1d2e1b2446894331d82103c61a815311e2449c7258f250ce93a5e6a180b5014e01944668ec102a623c474b86930f1e1eb493d554d82be1f54099954d013606f41679487047a145458c8d0f0476073439d8cd3051d553609987d5033601944cf88f11d2e1a4c34a863b1136197c3c7811d0cea1b0caa687ad224e103a74bc5591d2d56ae4fc8a2c8337066c2ca8e6715523b02733c7b30b2a3b026ddd08b021916560cd80650aba16543d986c31d2e399a2cac59500ca56bc3618dbb026656aaad7caa9033536ee1678dbb279a1b4c08e4dbb91da36ecad355ab91da066c3eb8065166e1a4c34a889b0cbe1e3c361954d0e9246eaaa6c5ed238a36344638bdf0f85399e47687d70f5e1e8caa686930d2a226c93d91c5047e21fc1188e67126d553647687d70aba052493d868d237618642b8527b9136191c5d18ba7169e1cf4880882d229321cc6734dbb8aba359a0cdd27b0b2a01943ee86b71b76066c7b68e0d16ee35dc69691489b7749ec167859500ca15740b586b71b764f36214932f993a068293dc0650fba48aa6ddc88d190f36ec2cf47dd91da2b022cac0650b2a1f744778ac10fae15743d787a30f661b0c7608153166e1a54ac786930bde17c45f3889b162a43cc6f1927b06652b062ae93508fbb165464e84f911de1f5c032855d059e2b049978239039a4d4447791bb0fae157437487dd15fe38145808d7716e2321c49b85a1142a284c388848d109e1e4488247dd852a054c3ee8ec095830b3c2ca8c9d09f223bc3eb80650aba29949d9873b0a32202446688cf17f63b0421a8a9102a62b029d9c4f92806328c11c8d8f0e6e12bc492882327654cbe39d9170a33712640f0519586460c7c4c14b1d896a0c7c2d08b1d06cd16d644a88288b2b23bc032855d0b2a46542da898f926a24dc92488bb131d465647787d70aba465449a90f7191241664f78a128b2b019482c8595232b43dc620459591de1f5c2ae8935126e21d487b8bfb1912202450a8a130dd21e4438888990b2a441287bcd972511416647780650aba16d449a89372b4e21d44168821117a1b0a2dacbdd11de1f5c61a8c3f1aaa35ac50988090b6a285437487110ec1263e43a88208b6b569437487910e7a1b82032c1eb0b6a0192357c14d0642378a032c1eb088a10e403288d1131e1abc363498f83d611140328439119e14e2357d05903d61114357843f085a019421c88cf11a2263c477856b117e13dc16d919521ee073457a5195911a1b0a87bc7d7126e310461a87af0f462c0c6aa8291142a284c1208711265d41660f584450d5e10fc21680650872234436187d711de56924c7c8ef0e761dfc3c087d72b491abe0f5844508720194467911080cb4434032459588aa25fc997406580ca13dc16d859520323b6429985391d1a072a2cac065202613dc9e6406589ee263c3c08d8f0d9a263c2ca84f70f020b6c05382390d5e1cdc25781fd0012019482c954d0395416627b898f0f020b6c0538239095e1abc22f850103d611140e6842d087e40d43eb856b232a1ada4c7d10d131d373e454838d0c8d263e0f5843f088a22344c78939186a355421684f705b6363c27b8dcf0fae4daa6e7c96f0f6a40d42b588ef1429263e0f584f705b61dfca0b898f1b1e1cdc57ac19f0471263e3bf81eb09ee0b6c0cf8d232806363c6e784af03f91abe27b82db08b211f423d85310f6a1dfc82c459589ee0b6c3c080a7047507ae0f5853308b2165452d87b515dd165616d81eb0a661abc23d853115ea1ed43bf4317a22629a20f5c5951f82296c52781eb119e3f920f5c2db0b2a3f0452d8a4f148613dcad595af03d60c5c4768935188230d45488d550f6a2bbca01898f0f024fb411c498f8f6a23b4369898f21ed3bf63d68be6931f4fb477e4317826623b43eb809b193a029c6a1899f111a02d42b595a71bc6310461a8323063e2a447258d550f621e841fb86932b1e396445489830c8e2e9c62941eb8b2a290c7e095af11da296c16d84f72b561f5c52781eb126a310461a8b231522392c6aa87a10f6a) (ReplayFast.packedGroup 6 0x117c0f38eef203a12a4a07434f869e36127d5c117045a1dfc50e94172b8d380615b8e830826079c7d54a1d8d8e1aec08b8193033a067c053805f111a08b46a1810b01360194700843d0f7a29043bf8a1d1b1d0d3e1a783da943b29043bf89891316374c6b78a1d0a7a27ec38381ca9c031dfcaf0827f037e070471186c9090a23346968c41186a2a446cb8e4b1aaa58e4aa4855d2b9e038431d859b098241140a994350d1a17bc2f68a13142a273c7005549948244f2822d5cf01c218ec8228693286b237c4769548a08b23c482294350d2558e61c483a311e215640a983f6abc309d406d823d0efe223476c81cd2bc2388c36484a7095623342098ec902a631045818559052d57863bf95cf8f8a50d63f28a41103141163e2904511e2054cad38c41186a2a4472583f70d260e24a1a55c7859e350c04d8e3104ae506476c82b12b530704823554d8562070490e55499a123a0aa74ca37145508be51b822ea5f74bec2d053ad91e21564ae7460d8c7e19b2116c4f700be045c04d8d4301222c64272860d045a088c6998515266a15642598e230b322ddc6bb8b75076a14ac28080b5014e01ac9d693ed8f7a048a9d6c88d2492569cb05836d06d623ac84182f729d14cd67188eee8c1b0e9c211899f1a6638fc7d58e82822f183499a811716324cb4295536b882a4b2c4c3834aa66b183453450fda86e295a306c11709ee12cc48290fd0c1a017c36686c724a7233469650fda756045a759c8ed2aed183608b8b190c1a14aa733c8bd21dd1db62ac85a08c1b045c58c87b50a510d067038c6a822f0d0408b860d0eda399c75987b5146d3ace30683410f6a3aca86fc875219723a449b4eb38682045c3b6860d1cce28aa3b6c76d0c192636488890d12491c162ac815305291836534805f022e019436686bb111a10f430646998bda260a306ca4105ba1dfc9b58116887b15743064117822e29a408b82c30efe08ec69181e520ee1b341a09423087a017c477888d0d8e1a6471881a10872156c49b8c351aaa1ef4b1c8dd312de1f1450a46998efe0b0c0e290fc887b045c3bf82c302bf2904a58411785860d0408b8e310d32057c4c681e503d2079c007845f021609741d381a101c210f4759910d0dca08ec382870721961b0c32988272759432e36987b5081d3ace1a082c3022e38c40af898d03ca003c08581a108721a64a11843d03fa017a4cac8ed111a1de6466892e82bf0b0c0af41c7838e08ea34cc11705861a640afc47b02bd1a6671882c3068226340f281e7001e117c085825d074e144407086990569045e161834100be045ca11876d132a10e43bc81690d6e3acc7fa90898ab623bcae74ff58ffa496486f8cb89d671ed429e4cb9a4b2117c28a82b48ef30d044ca8439022e1db43bc9422932b0d044ca87b52c7926561618117034205a43b6942306821de602f81fd0f6a1ecc295853d146e103c92c845f13f2432caa441fd91e2156c2cf8b770f6607f23b6d3c506810ea647895a68683388c167940327da4d620fed5c70d85057e886823a80bf10d464e84f902be0e141c3830d061e0c2c02f811b059e500c0d08e3103fa4d6202fc435193a13e41c3830b061a017c1618e3103422634085921e80bf327427c843502be0e1c185830f061a0e1402f876d0dc61de41a0800f02160ea44e187071fea26521a0c7790dc613e41c3830f070a0cf40318341046e1c1c97e8f2e8edb327427c843502be0e141c3830d06160c3c0e581fd221a08da1d4c4ad10d6117c414834d075107f603184ab03fa1cdc3b689c31b1e25b4525405f832a017c4c684ab03fa48dc371944a82bf327421a815f09f2494a4c6cd0f04721de40e5415f931a4cd4b1f908909f2327421a8385070e0c741858cb902be0b7416782c3245615640a98eb282bf0c740d081331c62057c02f855911e20d341fc84ab1b02343c11c8c350ef21dfc0e5954d12694cd616d8eb4997310d464e84f9070a0e1c65c933503420b7416787b50a554cd6b1f8435193a13e41c2831d211204cc718815f0ab223c499a498dac7e422427c8c9d086a57840d0815f1c6216543bf823900ba0e141c384ab06160d340fe95a9149a2632b1fc4f9193a10d48bc55e1abc20b72844c4f9193a10d48bc8435193a13e4b1f82dd2bc242244cf800f02160e8cb208d091d0633e418783daac830c2cb2043a98752145428880e1115e3a0ab20c4f9193a10d41c3563f89f2327421a963f034245e44cf563f89f210d408581172116003ab1ec1eb218558ee21a837d08260c344cf5639949a1dfc16e89c10476256c4ac81caac6f216c38e8ed4a11b237c476908d1dfd58d63ab86b6ac67410476056318fae40b2a83c16b0ffe10b420d502d91de541c95c447388e621226fcd107146e28cc6fc902cac5f16fc2de95b4ac5b27846a4562b93121b92b14ca370aea35ec4e05627aa4e0daab12c7f70dca1ed4af35623899a52346b09572ac434b045fd561f919e0a72b0ec7ad1795586e4ad840ea7131fdc9c455b1801606f4ad856198eaa1d5c0325617919e24e2b0ac8ef2201584e3fb938f081d58463ab808b23df47bc404560f803e0f22b06c751035208726b0c4cd011652343a281d31ac140263a29008ac17239445d8930ac1331446558cad0dee2f9ab03c8cf0a31581647795da9fff0c347ff882725c5580e3ab888923de))))) (q (q (q (ReplayFast.packedGroup 6 0x3e8c60b84c31dd5305e21d900d059a305a0f5c92b024607ac3de853683d709947ec8fa303d6130c79a89069fb307ac1329113265a130c2ac93710eda10dc7f98adb22363d52495c38312552b6e5bb8da10eae1ad40a2818d010a200a4aec4c31e6d24ae1328535098607ac7d183199e6e241a132c1eb08c2017c132831908761304886892b12ba0b4c56d8819208e070405885291f07371c22f4adb920e3cd40448e0892bb24ac0f58265063210ec260805f024603e42d18b771b423e64483492b84ca0c6421d94cb00be0994495808902462ddc6d0818f01f23712495c92b04ca0c64a65843a9257017c0f586b5028a048c5bb8da1031603e41c1cdc502450c6602f81eb0706443418c4383a0de0c0c88983a68633017c0f5838304ca13044a0805f03d60c644878e0901123cd4a59431984ca13044a081eb08c2017c48381450ab6048c2d08b77063236848f2431996ee36845b88d8100be0c0c16388df120e38240a2892b01120fdc0c4838901c60f6c18c8e23037a00b46e3490d91fe3962132c4371282237c0f5890d086e017c181906f0ab613e4091895d1b1e218c56d830f04ca05147c1838501561b5405882c71f0b411c40c4f8392de0c74256837307f2249459e957f1cf7321472c4adb86fe0e1c2568f8292bb07ac21b805f07061dfa486c4f9086e017c09189411e5e243c187837f02623e1436a877e83d726847ec81eb121a25045348e090246257456d8ccd09c6388c3de852a95b7326c18789a11b860e1c1bf81ff005232924aec9a114d2326c187895d120e24443f288df02861dfc98884f919a2370c6c780e312de4d540c3490d9fb207ac53489a1278a326c1878911121a25760358fa322f524360f58461278a326c187890d1fb2268456d895d09f247cc163837f25ce39ec605cdfd08bd2b6e7ec9499098607ac2308c730246326c486895d1d5e069c56d8c0b082210347e94c0b824629a407c8c730f7a530456e8af104de08f429582b508be205460554c1843a1cec56394a389c64a6256dc7bd12ad2576823895d0fde202c56d4eaf858239563b2881883d73f644d0812303d6241c70493c511be326c488882b1d5e52640918089294613042308eeb0b4603d40748b7116ea2ddc7258d5d076a39fc6d08e73031a001c6e8813315a22c4472a91d3208e1fbc0589397065939562288e5529821d145f381e30fb218f4109868d08d218641b654c188a2086c10e81e308d229ec1b2887b0669395636d87511ca9528e2608a84a9330b347b84eaf8112050c75793112086131c07c81871e3a2aec6ae960c9d5f130475754839ac6532aa35d46b02453f667ec812292530184308413189f254c2097c12f001604c2493c929104e249a569c5bf15a5512e30a94c09023204422f5353903e4d4aa1ad6250fe1501ea8485349b4b369429a47eb949a1faa6f0ca371bc14ce63ef9338a69f0aec9a74d15a7063452084c2bb02115016169827ea78b26844a05395a89e520a60cc0551831442e51b910a94df020c5375381a70229220e4c2df03914dc62ac94a2a6c720eca8e41f7949a07da987c2c7280d08a61149404a6170af49ca51c1893a470293bc3cd24f947ce006930a98b721f462d4c2f985e29721a7c2bb069d476e4789434865b0b4c19651d7911249da8e9c2bb23b545860a194baa24f1b8ca86510f81f2526286ec7d72a552bf64458afc989f1f7c6274d31857a34c27e7c49d1f9d325e0a28c96a11b15748b050258faa40927acc0531eb134ae41991d28aeb05e48eb452f947a15d2018cee300610e9e524930e84c710bc86e422d81ba098a01bc037289507f62df88870c5907ae53493c503fa12cc35e8a690846250448887d300be1b3c3ab808b209a07ac4048bfb15ca086c1168d870d9e29a40e689110fa61d5c4048bfb1b2e14bc6d983a68a5f244439283a78b3a334415e8d2a845b29a464d81230f62255a0fec4231282326c0fe89bf12ae4cb453441fd8d7a29a402f81230f6607ae4b78a6912221f4c46f86cf0eae022c82684cd10122fec5f78ae51aaa086c72c81cd0a96322c66882bd27c619da02fc05f022f048c53493c51b89042612b94191ddd017e1d38091022e064c0cf80a700be22346a1806b03fa07ac03287b50faa042449c957b18821cf43a48b231522365cb1c87a11796167c2a585550ab2153c2098b4b063a13041b541eb822e029c1d381fd0da607ac0488193033a08b42978a650f6a34c2822c8df11e23eae1d18e828a5f290c29a85230a5e39042d4936303ce4c9c371901c83fb0244ad683a683d7045c0cf81fd03d641ba0fec05f022e08b41d3809103260674053888d1a8607f471184851f5604243d889391d82310461f8d971ad6167c57992050a9e47cc2d14fab869e12a4887434f83ce095c77741fd874e1ed404840df88f20f6a048c09101be045c0cf822d00be350c085809b221a0d3a048c0df074e045c0cf963d00be064c0ce80a7111a350c0858091013601ac51b819b0a7a0f6c1778319104a208c0fe859f16ea2ddc1da8d7706d224dc18e8a1d91de42320fec54b0ab63a0c9b88e0081bf045c6a180df074e029c085809b03fa449c36487b30ce907f608b8d43033e58f41d1805f074e1b243d98ec103fa103a1d3c117032606740cf822d1a86042c04d805f0efe2874ae38fab149a0d3c1d380db0a7a) (ReplayFast.packedGroup 6 0x1cfc370415791de234449a8c391cfe31045488b23186a01ac0538d43193a0d141d890d90eaa02d4316862b03fa17042de81570ac22d2c72d8ce10bea09ea0abd5d7203e29cc9898ab107e6055c74e8f4d0bda19f44ea8bd09a4725544d64af5825a28f411280d51d821f4c529829d11de293caee86c301ab4d7c06a48178fa605147cc8e81156d126e7cc8da32355035609685a901a90d1644588890155035629c82c5068a0adc15980d5038a09821a2c12d14a60a7451e88ef149e08940e28acf058a1f1429c849b068a051440b876b047201ac0c780f91c29205e44495488b4b3b6411c9019038206fc00786e508be4f8c7de449b825a294c14e8a3d11de293c11281c5159e0b141a294cd03150d166d08f4117ea30fc40489370e761d54445945c825b16941a2849b038a2b3c0968539058a14dc07b901303ce0894a6087c52082048ca9b95291a1e08e43808d448b4b07145678539058a404c0f38533221a3a3480e412d8b4a0d12014c029025915ce0a281888937071456782c50b4a14e480981e7093653043fd86e515ea1c040cf8d0e89370b140e28acf0b4a404c0f385330a720894a60849b1a8a407224dc6e31b6648aa112c22514aa0d161629216844b089424d9047032e16941a2449b844a29540e28acf058a1dcc809857903ce42f40cf8d22844b29540e28acf058a15cc3f98c8d20de14e480985370af2079c85e823920320894130800d102e54dc24d4817838a2b3c1628573191a295482387f52026079c11c806b0af242f483787f3084e110440b81451d1a54440c4506fa99a14e240bc77d015654aa2b9c2c5038a404c29c85792a11126e0578e08868b0b149b441c58a4e126c40b8345038a1494b12857308ba116c16285151c824fac15a80f7119e1f148379587084e23b48a98145186e310461a8f7f0a82392c8c583c911861ea40c486950d26005c02287bd229541be29293ed2c4a15cc0e28515068a4fac22e8e410a4a03dc24d85ad102e543490a4817838a589422e845b058a41ba24dc1c52c4a15cc22e845b058a205c24d906f8fea32e240bc4f714b616e224dc345038a1494b12857308ba0b1440b906f0b72145428980f7119e12cc27993eb056a3bbc3e281cd03ca4dec3de88ff028a048c35f888b01123d2424d9114902f0d140e285252c4a15cc22e845b14ba547440b84f31c82097c07b851327d6476c8a98c371efe4984a184817ac4a07142b988170a2a4faa40bc8172c4a29741a281c50a4a15cc162953101ee148aa98d137188215040f2880f056a147470081452c8d205e0e28573058a205aa8ed62514ba07142b982c5102e01ac1a281c50a4a58942b9850108ba116c16281cd04461454720851327d60ad407b88cf242a476c82389351a7202ac3738c37188230d405a8c4f1efe15041e287a903122f2c0a28b29225a22541cf48178a2a3bba1a2c5272c4a505c29241c58a2a58946469625038a1b1c22e88170a490716b128573058a071482393fd0565071622e8e410a4a03dc80988cf0266589416286e72a6229742d88a4914b60d148a98c37188230d47bf854107921ea40c4801700d608e411d81cd03ca07142ee800f016a547435f8c4f00e23372a98c45d1c82149407b8517202604ccb12845b2c92241c0bc86b32a620a9cb228188ac93592422e8e410a4a03dcb128573058a206415482250471592622e8e410a4a03dc80981332c4a13cc27b94b327da44dc62085412c8f0624a86c0892a1959167a08c3f1f6116de44585b6ac870bc41df56418f6a404ab1fc1bd24cd589622e962515dd58f639d823aac731ed414e56258f6a149a352c2c524420acc3528eee8acf0d0c325449b863e25d42b3849b21b1585639f874b1795578631e864119b916de07c88cd0b6d574e20c8f432b4d571e1dc818aab0b1a8431c48d991be23bc75848cf91b2233c09155498f8a1ed45278a3d0eaa5852a9bc44b0539542e3b98818a42b542c52a829d089648546ad550b91da233c90cc935115b22b4620422585be0894704950b05663bbc823921909e64e0290cc0551dc6048c0ea80af02fa071421794970f7a4862a85c2250246079c57788178f7a404a112c06b05be08945248a5b101e0ad41598133102e540c89b422580d60b7c11282b31dde411c3fa8c8d0266542c27980ab1db21c1c0c48d852a233d044448c3f1c6d542e03581891e8230fc89b84f72a223b62112c2df03ce088c0f2821f044a205c2dc8aef1c82404c225950b2a1b1ef435f550b919e01ac057888d002200bca59881911da411c4978709186e31044a18f7f1a9e15044f983c50312273c4e580c1027e4c0e981839ea7032974ac2481780d60b7c0f38e412026233c40b950d11e20514a854817901e4e0415a88171881071e3728c8d038d097e22f825d1a72097aa98c8df11de1604754552b8d7e0b7c279823903ce404c11d957f0dca54763de81c0aa1b15f421384f31ab5455e445915697ab1d746c68bd4a7c3411c40593e0aa13079ca60c2b3056e035413050e985be43a2a4cc31d2a6d4dc610b821d0082078a9aac38b0a9a0fda8f2cbcb2b42314c17895d3130945ee161948704fe4cd40f28f6ca237255c6c24fd9864621e41b54fa39b52352279aca6b12571f840f5c7db1795045e08b812312561ecc0f54c179f321ad20f5c1eb04ca24ac09180f908c2)) (q (ReplayFast.packedGroup 6 0x17ec78887431359035606a810327da04b4044805501aa014c0c78f41187e2aec73f8ab91efe040c52481c52622233c1e4931505e616aa081c0d50af204b206aca4900aa2d64081931101aa41c4217814308323d0461f96170a71040e096808900aa0d747a08c3f156e392c7028b59020605bc2a4410396b2292416f81030a7105be02a814305be05ba081c0890246040c07d818f15723dfc98384d70f053a06841836889af03ec044818f15723dfc46790391d1e2aec73f83b51e820f241e282f31186414c84184d696b3292416f8055111e269e27b953e89af4ad45778485168a4c4c6d28b590be251e447e84d7134e21823c1c42f20e116ae3d488cf111a52d449988e916aa2dfc3de87bb238a174c3144579991a0b7c52488190fda29240e2931100aa050c0448053030e0b7c85f842f111a2aec1da86e50dce1b5caf383b11492071498880550286022402981871e8230fc16f90bf085e2234a5a8ab71c96381455c8f7f15e2404c98a84852a9623a45aa8e0721f62b0c32582410a06442413741c580aa050c0448053030e2aec1da8ab71c96381455c8f7f14920b7c0e290bf0a92048c081893d260e323440c87c50fda4e2c37286e70af2404c2d68dc9090a223c1d88e5b2b323c3c47e88208af301546e085ab224d152616f843ba17e0b162258536838b01540a1808900a6061c7a08c3f156e392c70282df27da22340b7c8f1192a3b243bf88c71176552a096cc8d14921fc416f881881ab29243568089262203ec0c78f41187e241c4688d2c80ab0b143c18e8100aa2924a5840559d021e0c0e28acf058a0154035936880ab3a0421d812d00aa23bc06a854902de15e43de86ad1c030514ae945799d0204b402a8579028a1aca2bcce81087604b402a88ef01aa05bc35f80f92a063eba02ace810a921e0c0e28acf058a15f402a936900d6076404b8579074605b4210904f101e38029b4c2392afe079c0e3845e8af3035446780550af210ec740893511da1aca2bcc12d02de03dc45640558afa10ec06a812d0a921e0c0b781c5159e0b14044888d00aa117c72088cf01ee24e46208541031204cc2bc82b508f608ec0ea8260a42b313c7eac13f19b915e6096816f01ee3a042a4843b038a2b3c90a87f280ab15243c1812d038a2b3c16281e700aa075411c4055858a0714567878326be05bc2bc81e72032003c02a8fd49d033a040b74c11948630429afc2392ae24dea609c74917cd15260b780d50f6a0b142a482ad02de07142d48e4103ce203ca604aaf828a1ab22a4c783038a2b3c1628549047208ec0f481e71826117a2a4c12d02de03dc06a88cf0876152403587b526be23bc5578934a6bf05bc06a87b526be296c9b4535f825a05bc21d80d500d61ed407b88cf0a920d1449c8aaf988215040c481450f7a1ab22a4c78302de10ec09680d5038a2b3c162857d084e16e49af88cf01ee152423d847d04763b640358d39015607340f487b5016a05b46178a5b149230dc6208c3518720d147bf85411cfe0f241e287bb0f5206241c48aaf009618a42dd87090dc92abea188aaf02b244b4627889517ce37440128301238a18a2a18c007168e1d0c82f535f884e15f49af5417800e29fc6708aaf104244944748158a7531c5c5f3535f9c8237f47798d39254f05b4910c3a308254386afb8306a0bf01f4012862c8f0703540b787b519190d2607292a682df05bc9af834882df4ea40968349087614d406a81c5159e0b14910816f191a233c886876b111224e461c8a311cfe31042a08c371efe1cec3c18d0f00d618ac31687a10de2291c7dd80e7031203041e24a47804a291a7ddd44b26ba1c745bf91f1197505be162834927524884646873b087614d406a88cf02de0adc88687c50ed61a96444957a89bb25cc995416f838a0b141a493a92442323429a843b025a2b3c26e85b91f761a940bc816f04ea112c7fecd391a1d3eee64686d90ed5291e07983c889bb0d2421d80d514be44321a4d3a924420b140e28acf273e04b421d8ed903822034823921d06921b640554349838a0b145678ed903821b9429a812d08760b140e28acf203217d40078ed9037e117c1a7816d0896137440682570382411c06a8f7b1b52297c1a490e08beb4e7c00685f4901b3ff476c45f580aa16921a4c34910463eea21dc12301aa071456782c50bea10ec523880c8beb17d421781c5159e048c06a905f148f1ec452e45f5824603543d885f48f071c0413a8f7b0f0517d62fa8a4726d31fd4162954e8beb048c06a9369088217d452e87bd09b94fae09e944ca73f08ec11c81bf26f7079c22f5369a6d204b409180fb01aa0b143d887a50f6e297448388191c12051447f87c50112062477b8e03157218fc7bf930723894da6091935f81aa1ec464652178efe476e40c95a91db104b609680d50f6a0354a0b812ca0df443476c412da75204b280ec71717d13ef668781c1037a1b9471887fb29553a063da80d49c871ef457ac7b50d8d17d699680d4844b32741c38d0f0472055e3808036825b071456782c515de2dbc0f39487266903560e28acf058a08940968a53149e28f414e80d515ea14dc0ab935f0bea40343d98f5a9b47030c7214d458f921e645094ab1914a276a2fac225025a294c5278a3d053a035457a853702ae071456782c51a1e08e438086e50e4a0adca60939e84f7) (ReplayFast.packedGroup 6 0x2ae45788bcb18a6311c46588bf1c0e4484566888b0f6a239c42a8859134e201c24883b106d20dac7ae84bd196d124602a80d5025a014c10187a30f5e2f9c27b8ab71c0a44845b6807b00de41ac53f856d047e124227bc18b031e01ec83542d1919622fc44587b50f5e014c5fd8bf517e615045918d771462062c0c78937027604d403d8d6f20d60d1439f8c4519ce21542e789ac845b015406a812d00a6080c2db805501aa444c0968053040613dc44582d1045a2aec6d08f41076a2fd461f953b127224dc44b8d17217e336c210813b026a4fd46b7c7a30f5e44845f38a7f1c0e01ec179885906d1345e7a08c3f1b422fd489b8f6b0f6653ea66dc055025a014c10180d5222613dc7a08c3f045a0b4485f842127ea222c49b8939112e36845fa953b157628c41da8ab71c0a2ae457887a30f5e44845f38bcb16da404c7038c4718a6121442a89a7100e15b4000806f0762394c65bce5b16b3090413749a79ad2173e4da846712a913de16884f70b9e443489945cf845a0b44527904f00aa0354889812d00a6080c21d8c410a8216de7ac818f01124f3a21dc7d700a64fd49f8857917f22d546738e07164a2dfc21d8135068a01ec179818f20462ae455b8f7f1c0a1ecc3d187af17ce1cf438985cf150609a414883bf0ac60e7a21dc57927ea4fc45fc8b251c0e1f5c029818b15722adc6d08f7f1c0a2fd47b587a30f5e2f9c3898295051e158c2b4823f073e590c3254345827604d467042d181aa1ed4096422d80aa0354096911300a60c0c10187b5087507be3da8a3c825b0154168834509ee04b418185b6825b0d1416880d500aa444c0f78fc5084e07245278a4300d634e405587d7045a14d457788cf1bfa035c46f8519126a1d2439e8c410a821e84096422d85a207bc2d48fc483df07bc02a80d5222614d429c80e701e608b4372870b134e233c3d692050f422f2c53f8be7266601bc7a18ee4845b07bc168834509ee14d407d80e3221a015437181c1280635bc66d827f08ba07541168acf8baa19d24d3c34509ee44342e4ca4328c107be02a834509ee0b440f785b7948654fa0f7c0d5222614d40f78f41187e14e446787b1127224d444688ed1c2915e643a908083df0d1427b82d1031e01ac7da940303dd0d1629a80d500aa444c1a2888b0b6e1d2c39f8579127231042a085390f421b845f389a720d61724772452f92de14ba2dbc0d522260d1444585b70af255ea2dbc34500aa035488987cb0b6e14e21a2c05501aa444c10180e701e60d145ac873b0ed622242bc957b12721f2c3e88c411872150473f8e6914fe551c370434580aa03548898acf0a622bbc6e08579068a04cc0a094d1084e486a5acc4f305a208ec11c81c103df1b940f78aee959f035402a9113060614d47c68f6b159e3e1c0e44acf959e3e347b587550dd254ec70a888b1c6e310461a85411c964b5c0c1878f0dc12b3e07d8d168b9317240c549a7919e222c2db89390e9631045f3807b0a823b923c1cb4f1bf51d76a9d95448b9301bc9e3434580d60d14a7345b7919e222c49c957b18821f443d685410dc22f9c772807b00de41ac8de8a7e8b57586c6e04353a06a28ca16fc3892aa1035e20d80d7082904b67728be681ab015416f80d50406014c096830328c6292434d80fb196e14e41a9806b06ba3d0461f915286a7015406a820300a604b418184f315de14e44f5832c825b015406a820300a6072403582df00aa035410180531f8a29540968535119e03ec6178c410a8253da0e4c42722c504b602a80d50406014c279877d0156072206ac0d50d66035435f805502860d4c09685ab0b6e55aa2d5c05506a63d647a08c3f156e381455c8f7f15e204b4029814301aa1afc8098537090a382444588d1262a52d44998abd078a23a470390fb0a06192a096c4f700aa04b416f8a492a7d0d4e0968a4905be015429c89a701aa04b43be8e09111601540a182df14921afc4668939186e310461a8c390a822a447258a31031a062ca27939500d601bc07d80e9000e29cc5ec81c9209e2e2c59284b3159e23c42808353103e18fcacc86910fc218021a9c39d07ea0d4c7a68945108241a42e489af0e221d72096c0d500aa55ac0968a5514b616ac0a188ed0fca44dc61b8c41186a3dfc2a08e4b1aaa3d640c6818b0306458403d806f017a001c5c5956913961e64a20914a8b570354359454985e647da26bc8cd0d5905be47683b91eb104b606a86bf00aa0354181956b0d6623b40a193110a9203ecae340d580aa0354181816f025a3f043c1412d80aa03541818089111a135c2a4812d262203eca72412d80aa035426b812d028605bc1b0853489af015409681430d5904b6446816f01aa10647a08c3f09ae14d40968579919e14e2096c12d1265135e26b80550832035418182df01f61524906904e89af015444680d50606022426b94e50a9323344688a55084243a226bc6ad111a0354476914e82df015406a83030112014c0b78a5521d24c44217818f111a2adc55d8f411c0a392c1da8c3f27ce135c2a486ad21ba060c8b085ed0be2416c5d38ad70af2191c001823f297e43b22bcc0551cc652fc81d4549911a014c04481c489af015406a830302de29548749311085e2234029808902861ab40e2c8d129c905be02a805301aa02249f6888d29ca453c466812d91da1ab2081c7bb13e2))) (q (q (ReplayFast.packedGroup 6 0x23b43f28297191232145818e930d260fec063829287f7015406a806502ca070c4768297190a35dc26487e502a63a4c349869519122a444e689cb139e15ac0bf843908de16a41fd831d10be2bf4673892f174e170a237cb2516522fe45d388510ef2191a14bc1651396273c02a80d500ca070c0bf81b102a615ac47687e525721e744b8897508de2f047258b03152230d42648e0710422b545408b2b09e60784199829707f603141ce44f382ca272c02a80d500ca070c47687e5257225c42378e4b186a13244108b2b1c0e2bac5e08a91160627344e7817f02a615ac21c8005073a0fec18e804d15fa0a5c4978253119a2bd2237c05501aa01940e188ed0fca059495c897512e215ac3ce89cd1396273c0bf81b102a61a5434984f315b216dc59f8d81160230d423784c914e207846738889052e2e9c49780c70b87233432344f382ca273402a80d500ca272c0e188ed0fca4ae47a889710ad61e740bf81b1193a13cc21c8b9310421b84463887d099230dc6208b0308de18042e19261108116de5408b2b0b520fec02883328b5303241ce44c9918e2662237c0550386054c2b587e5009e0a520d8c1530ad623b43f2888b0d5e378ca108323063e310461a8a911c9635541fb86950d264e4c3ce8a13114a03241ce8b25171a115c5398bf90c020bdc2e38c5a82ff070c47680550fca059406a8065119e11bc2b58153126a40b47ca8c37188230d44b9897112ea3dfc5488e4b1aaa0fdc1fc8e770d2a1a4c50995d70f323cec264817f0362198474744c9863a0e340b2805501aa0194279843f193a0df419991cb05de2c445c48b611b9e172c62d446f81aa10b40b281c300aa019423784c914be451a264c8ed119e222c4978c370d9a1b1c11288ed111624bc61a8d550fca13243db8f1289931f942b185690f6e23b4445892f187228c461a8d55186e353c3d284c9141a27cc4b98f38899327b450089af135a13243a1932a88df0354216816505b601542798c9d08de3f1482e85b92a82383a237c0d5193a059402a806514be1b1c3de81c8844b16fc46a41c381aa3b040b287b10d7506c6466888b11de24c46208a91186e0fdc1fc8e79025a0c8484193130b9623520bfc38d254a373c8a58ba308ae2d3c26481b108dd059602a80d500ca173c0e1822502fe10e422285a902a61f9444588ef0ad61abc49b8de3188230d41918a911c9635541fb812d1cee1a4c3ce8a13071a1e640b245a982fe336c65b853882cb222c4ed8c6914e62fe45a7894b0b9a05920bfc5390f3608942e78055038615ac85d80d500ca0b6c2d485330a6e404ca0f848516da223c0bf806b0b6e336c3f281531a2e23fc71b8c41186a2c8c5488e4b1aaa0ec473b86931426396c3cc8c6f156116de02a80d5222658642db417f80aa0354032822505b642ec0e1879b202616a4299941f16da223c11c8fcf28521cec004800b034205fc35d85b70d792db60538fcf2852002400581a102fe1ada3cdc2250386173c02a80d500ca0b6c85e8fc114aa14dc477888b0fae2db48804225a176035416d843f19be1e6c29c9013044a12ac95e4cdf81aa327421f81c321760b6c02a8a5519b616e429c853320263f3ca0f9175285206823cdc05501aa019488988890386173c47789370b9e015406a96190fae35320e1d0bb0b9e015406a94271f8229543eb85271b9237ec66f96191ca6070c6a6892e8387394c06a942714aa015466f96191b9242ec29385cf0fae3f047318ef30266267c00886d3038607344048bfb17ea2c0c749828f0d2652ec3cd80c7113617c48a541c381aa327402a806505b6343c11c81c324063f7422f87291bfd3bce06a842d05b64f343698dba9cc7035464e82db1d8205ac4688ef32799394e85d80d5284e3f0416d842d1b92173c52a88ed02d64f347298e629de741dc19c8ef29cc7422c7b64e5381aa48aa66fc0d5284e295466f86c29bf7035464e842d00aa019416d8afd1bfa54d422f4dc980aa0354a138fc100ca222c2e78a550fae14e43d98ec10d8623b4b0c91009adf2cac6374d1781aa0c5a66dc0d50d751d764da89af0e9625522e7c53901aa0b6c85f8cb70b9e28f43ae8818996f0354222805500ca10fc445842d087216dc5b6d6190e961cfc3d98ec10faa054c4788937188230d43d18a911c962d3c5a386930d2a2e8c5c593531b9e5654300475d81aa0b6c85f844500aa019421f888b085a1d742db9619134f1ecc361475d8f8a035416d90bf088a0154032843f111610b421c87f10fda054c47886c70d9a1b9408088d10dce24cc61b8c351efe392c34995990d2a18f498a91c48b9f1cec06a82db217e111402a8065087e222c2168c8d0a7216de3d985a79d8212f63ea88f1220112463ea910085a333e46e4422d80a616dc5fd4203a1261072096c38f11ca0fda06ac4bd0922035409687b505a2293c3d9822d00aa444c02982032026169c2b6843b188216de2a08f5929b6063a2b6d5c3081e262c67c95aa897b035409687b505a20154181911089230354a15812c85a3035409687b50a6e015406a9113025a014c101888b0f461ebc25e893905a21d7424844bd988230fc2a08d6b09ee54ec5f3449180aa0354889812d00a6080c44587af0f460b44a9d8be709ee3d0461f893700aa035409680530406444c3d187af05a254ec5f384f71e8230fc55d8a31076a) (ReplayFast.packedGroup 6 0x404a66dd035204932de09c87a51a092f3647c878f1e2221dc2f78bcb169e31b45d186470cc219645f08629173e2e547568541164635545e68c5d196e15cc66d8cdf827e062266dcbcb162e578419884cf289e0db44d7868105ee568479d8a0c996f1e3c22a85570972283c4d789ed15612f86038807d2bc11f0609186590c8247143a187c10c4e1894669887719cd1f0602a8f110582048c3308641172a3ab46278c5d039a32dc52887c117c232345fc8f8510ee070461384b31db132de7568c5d172a313c6aa8b9f0a821f7c65b868311f2339c0c48cd380e23f2265bc74329423f1c2a8855718cf1314992864a97931d0c6278f3c975b1a345dc8bbb19e219b4682874316a52eae31f89cb17561d0c2f6897316a6320c5064bab9396233c682866d17562ec46aa8bd118f23c4c1c989f30aae3ce2155ce031dee18fc8e242a98856295c27c877f242e2e846c7881903d2079c15482ab27de263420d438382461ef41c18123028a1ec452b8c670ab611d63fa8eae8707048c3de8bad057613e423a810f03ca025411c83830efd2eb65d6808707063b845e44bad81c611d40a28087031a36841c18a5716ee2adc6aa812301ea03a408b8bad0e761d443a28bc911fe156c2d084b3096e363c99594f8979357ac65b4bad85820514043818d1576357421b8bc90fea32dc25984ef199a086c92c8259175932de52b843718b60dfc1c3805914be34a262dc437061e3cba5e4c145010e06346d08b77157639fc55b8d8111fe156c1fc85a1063a122474e84b3070a0dfc97091ca88eb048c36a84f9057610dc52b877f1ece363c5d093b31a720254058825714be50141bf8475061e25b25d0c77f29652e36445893897132d0c6734b6d81fe03bc6704b438e9a1d045e54b018b022bf63fe94a494bf12b4435834c92970c3c1c3494790ea2204410479b87f2140c1fa46af91e21e7c26687410e9a2f9c48285b7926a24dc73388c910ea381a2b2d1e508a25682237c7d502a615ac237874119a64312237c1530faa23c42b5846f07ee1abc5a083f90ef2157c2db88812c0a24dc3a68c411606159414947798eae5692357c89d115224d434985cd977e30fa2dbc3230ad623c40a98b6114e23134a5d91951d2639ea2b2c7931bb9157e445811887f7137c68840d587f61b0ca1680d488df1f5459f8b3d177e2c046b58c850d260a4c8d58a131a8a14346ef43fb81aa444c47887d50a6a059602a87572226581c29c40d582a6015453486c70d9a23c406a843f0872022c44688d11d92310461a8c3916462a447258e7f0b86059416d86e10ea2427a16dc317052e0b6c25d8e5a862f157c67242db86da0dac17a82f3063e407c2af8e5a852f131c86341658c7a1f6c34940d594d223c436686c702a60b5402a853511a20354045888d1d92310461c816516462a4473f86ef09a61d6c8ab81fd052e407c077855f21b5035653486cd0d8e01548a880d514b62f248e08aee81ab1f9447881530eb6222406a80752a350a5e02a84d3186e31047bf8b231fb243646d241658ad6223404588f102a6310461c8b0316462a4473f8e771cf22d041fc83f7025a0e349c884c721064c4c5a585c71c3618b410490ce81ab1d6c2b588ff0fca054c4688889126a40b46f18c41186a30e44b8897506662a447258d5514622c4473b812d0d26284c5d08b61168a18f455884cb19e9015606a831701aa01547218164839327740e1cd6f073d01965d38c6c80ab019402a417f8f621b0a032c1c302fe0354216907114921e840b2405580aa05fc06a81c3085a41c452495ad02c901560e1817f01aa10b48388a4902ca0b6c3d8805502fe03540e1842d20e229240b28297119e019436188892c32072449c8c391cfe28c465d89b7091a03ac3d68ef50c5617b4a7f41c981aa072216dc3fb05b5072664e81c885b703540bf81c3085a41c4524805505b61b0cb0c8065111204740b28947052e233c49c8c37187256c47bf8e7f1462267c0d0806b1a8618b431580b51f760094b0743fb81aa05940bf81c3085a41c43d88a488387059406a81c30d861ec436641c3852e0594467805501aa01940e188f1126a30e45188e7f186a392c0a9817f05b622242db85c307f615942af85cd0f8a1f5452486c708de173c39d88188b9f3ce44db920101d6396c31685bd0dc1173602a816501aa01940e188f102a60a5c4678935186a392c2db85c307f6157c2b28f39111230e4518817f0d2a17bc2e69619195a1eb4ad945cd838601540a988f1052e059446780d500ca24d461a8e4b0d2a17bc34985c30b6e222461c8a31186e05fc52486c708de56641128ed70b971d3c9e045c38fc22d0a2dbc05509e71f6c3c7869287f70a5c0b288cf00aa035403281c311e224d46208a91186e054c0bf83fb2c321d3c52486c717ce11bc112922487f70a5c02a81c302a6059446780d500ca23c449a8c4115220fdc1c5838d1112378c0968c39146230d47258c3702fe0fec52486c708de4804112908288df035416d843f21490fee3ea86d30d26191c3d68df6874f22943cc8ed4852f03540bf8439074e3f940b2417f82ca015406a806505b605fc14b904f14be1b1c0bf81650f7a14d214bc1c311da01543f2816501aa01942b58297142632146bb83fb08de233449788890d9911be06a86c687f705940bf8fe4852f01540e181530ad6)) (q (ReplayFast.packedGroup 6 0x32f693c85b324c60c3c67c4105955a041448a8a7e8c0b24e449a884d0c09246e1869400922b01b4738465191d218164718e068a3739ec3d8851a8ba342fc620451b82fe50f43ac87571cf618145a18c21122a246c85f8c410a36207c40e88bd112624e228dc17f0eb21d5c73d9635287a18145a189150e821d345f385d1123642fc6208cbd0a3614ac20f8ccd0a7a117c6fe83850da2028c1d18a1c8a3705fc3ac87571cf658d4a1e8605168624543a0874d17ce174448d90bf188232f47dd8b771b42107c644851b126a24dc4648ce71096213c86385010aa2333450a8dfb0f8a1f5c41487ff02f2194493186d11c1d431e0bf8e7b0c0a2d0c6368915287a42fc6448c41126e24d44648ce7109e276c4038a0c997b31b44778e67126a24dc4648cbd19cd42fe6cb8fbb9f0a167c8fd85a292372454a1e8e7b123622f44708fbb1269246e48a87410e9a18145f3943d1cf63eec2bc8f951c0d245673d96350e761d643ab817f287a146c3028b430e821d345f3891b122a42f63d991f49f3f34246fc4915946e533c6c788291a66245248dca37104e246c4c38d8f1b0e4f7c24f895b09f63e7c19d5071946e27841178d870946333429e84faa0bb1ecc3644dfb883e0c3c1c3806b20ba063a350d299299e128c88d469f9316138c88546978966133420f86d122f118163cf8e7a8a3739ec3cf85d10d421d5c319869f0d2e18146fd90710eb218bc85d88290a3650f4b1a873b02fe39ec3a6874116863e7c5f3451b883e383c28d50bb861e48ba28dce75083e0e9445c8eff0a36302a7cfcc2118da377c6d08f4116ee30fc7cf88ef126a24dc4648e67197a224a7cfc5a30966130c25b9379045d383e22d830b1f3d377e6ef80f501d2383a852ce67127224d44759522a13f01241b5509380d60e8c77f8e8306e6152c8f183daa0e305fcb1a85d11cf64b146fd905d81f21b226d7cdaf2919413e0b88efea07f107c0bb8339070a0e04666830f07421ffc77f50258a563f9e666822e997b156c429884f1fce322450789db0a16167c65e83f29fcf15045488ddf07f203d41a14fd5968651f27e7c98b1c453f2643a836b10b224da7e1c87511d624da7ddd2c902fd3ed629e94d49f2b23249f94f8786d620cc1b24f3d92b6255c92c8df89b93156c15245d19b9239ec3ab943d1e7a174435b4f85896e4a7a2e8c8d10eae1d343a08759206203ec0e28ab91e8220c47bf8c3f0f3e24d45a18d8d17ce21346108b7f1c0e224c2e888a321993cf673d943d11a237243a687412c6a40c407d81c515723d047bf8cf1187e1e7c336893516862d3c42688a119ce2e8c419949c9e7703fc8b44ef396e62ddc6788da10cda062c3cf80c319b937263ab8dc90d6d38f691a85a09b93084473d817f0eae1d343a0806d00f203ec2d18b7316ee3dfc6d0818b0f3e1b8453f80c1078a234435a49a79d82048c883861f0ffd17a62ad957682ff1d640bf846f09be5902275c00d02b607ea237c759207e05fa0e2c0fb03890d8634686950186191a0cac0bd0c8d05fe2f491130eb21cec7f3819502fe293c27591331b1e403429c91a30592430c293845f095e2644b1981970ced05fe3da8dfb22263f9c2f487570eb21cec2e4817f119e23b449a8c3f1e821d343a0808525b238f20cac757032a37241b08759148611bc0ca85e922263f9c3ab8ef3134e4132779c8cf010a050c0c68f410f4230fc5a193f51b4b24d46b7c8e911c6339a1b0d113032a3f9c46785e90eae1d041b087b111da24d46208541240a345e96b86c286c3345c7f385e90eae1adc1b08e149a2f444c0ca8fe7119e11bc2f487570eb20b440428c931b910b463da904c832b11bc7f391130eb21cec52784eb2236363c7ee82d11a2e10b42dc9013095e12b4a8381951161345e39d875905a2444c2f491a30a710b467ee82d088df3f9c2f491130eb21cec6b78d170e761d642f48fe71ade293c6c7896f22261d343a0913311de1f5c2b59631257223444658c891d822c0c548815308de53cc9128be69adf444c3ab8d6f1b4a3bca797c8752a653bce92487a11686449449a893711764cc273dc7571c29394e46388bb1c0e45aa649c8ed0286318c49a4817870a512431c45e98bd214dc7f285e98eae1d64889874d0e821cec40b8e53084e17a473d806b0da202d47798c93148638f46e44ef3902e394c3da8fc29c7b233c71e8ee1988215040c7818d0f4203cc7ea4651904a1ffc0b886510d5139ee39d87590eae205c7298427070e0e1419d8dfd067239ec4e18d85148624943998639108e00e423c831a9cf73f7c24088450072117c7ee896d105218e437183ad0c221ffcac28e828bd3109c05486b7070e0e1419d8dfd067217a47ef8481108a00e44b691b50c7117a64e18d851486249437187330c7217a43614e53902e233c8898e5311e224d462085410eae1d343a087a117ce390c0bf4e638b02290c2dc4e539bf6205a721cddf01ce03cc707c3431ba201b40c64dfb8eae37226fbc34307ed377e0c7818b00f20d0a6e4c7b11c2936963a687410f4231045f385411a9935be35b87b501a935368108ee5274a039ca8248178eae1d64889874d0e821cec40b4d17865644ca40bd55521ae10fc5278d8f12de14e407b91330f6638547cc8f41187e2adc6aa8e4b11e205143e98817126e283449a8695119621441d34ce589be) (q (ReplayFast.packedGroup 6 0x1d043ac85d1126a24dc416884f1126260c6018c1a8ba3174428d858511da1f4c0bf84b70e821d6461a8e4b0f1e1e443468a1310b615444c189d318a9174628d858511da05fc25b874d0e821d645a19105109e174449b46a18ab639622c2c473018e146c0bf87590e76048c52585850fa61abc88d8d8f12de1a8426687b313c623fc2ad8145200e28547f4818a93c7326cacd46a182fe161409184730a361a842ad8a1b0b4203ec56d46a18eb2031c39d8a4b0d5e446c64d894113421a8421546af8d5e12cc28d858502fe048c23980c70eb2278c6668a21143603ec2954a2188563fcca098c9a9437156c4858f9893c7031c09186a120b91abe238817f0a3616143e984b31392286c35780c70eb2117c27d89e308563fcc5258c9b12ae27a250dc55b1e2e2712357c0c70eb2292c39d84a313f2361a350c473291e05fa2c2c0c70eb2292c3ab873b0b0a533c9ed8d8f1b0e36244ad86a113c2277c372845f1052182424f93de8d43031c3ac8a4b0e761614a678d891b1e176e6998a2c8b0b1d6406390bd024511ce738875908e6262c4c480c721f511ce3ac80c71ce21d5c9ed86e50eae1cec0bf851b0b0a11cc3ac80c71ce228dc6c784b30bb6346c36786c311e2234471e45db8eb2031c7388a370eae1cec4f089df045e176c9ed94cf1b0e1b94414895b0c12117c24f84a1144221ba2edc73b0eb2031c73889e10eae3f9c2399383081e1abc36744738eb2031c7388a370eae1cec35089e113be08bc50d8de11b0e261c4c4898b10521b9422f85db08e5286e51b8cf91436533a350c759018e39c451b873b0d4233e44ab94cf131641c2350c759018e39c48858d090b161a84b0d510b8eb2031c7388a37145a45044c590fba71e41c63ac80c71ce2103c350c7b31a2116163ac80c71ce205fc39d90fb0846442c51b8585045e1a844ef9071299e361c67c8de0a0e326ec83846a1946e1a8467c853d1a12490422f5111945a4b2c20a898713160d2a2c2ca3708ba34941d085852236363c67c936aa2171d640638e710e76409287dc7590eae031c3678e710e7643ec81286af8a361abc0bf50fb8eae1b0a738c7571ce21b0a874c52b1fab117c666946c9d7314ac60584129ce3146c0bf879f16861ecc06387570d9e1b247dd8d651bf723b475c4d518a7a14ac6054c2181ea51d25d1c9a122b9031e063932c954b0ce404c8384818f05fc3a09205018e274c3a687a1169e2e8c5a187b1100e146c2d18b7316ee353c6bb8abf154a231c49c8935105e23b47ea89f2957f238c80d4aa5954a339a4e9c4c3096e396a063c74d0e821e845a78ba31686311c3da87b1100e05fc28d875913a6451c06388cf118e3f8c6738aa51f76167c2a6910a954b23a45b88b771c9635dc1b0839b90a224da063c7570eb205fc28d87a116861d3462389d30736031c3a08b4f17462d1c5c58be70f62201c55288e911e2381c6108939105e2afc5e08c7b13e6436c5bb8da10d86062c48a819521f530860bf839b0f621d5c6208abf8a82365c2d182111ce12a963ac874d0a361e845a18c4713a60e6c3d888070e8224d46108c35000a392c6da869293a7114c40e88e313a50e6e22987a11686311c3a68759157e0e6c40e89d39176274c4a989351aa227ca1cdc7b10a361d5c6fd87570eb205fc28d87a11686451c55f80c70e8248145738b2b0f6a1ec43618139027e093c61088cf13de3f8c1cd910b1f7615445528b709843114c3a687410f422d3c5d18b4717162d0c62387b1100e146c3ab8759126a30dc61a90e91a9e392c4f98361298a254a55fc133018e1d043a687a117ce2d0c90287b102fe146c3ab875911be23a447888e31c0e451c46386c3027204fc53f8079157e498c7f19278957f03cc1808207957e063a063c7a10f62201c0bf851b0eae1d343a080c70a9e167c1038b711c9638145a38b8b05260a5412381cf184223a447186011b6a1a3a610cb771aee2dc472589350d2622ec6da410591e20fda063c7a10e8248143d8880702fe146c3a69059020a2dc45bb88f102a615647028e4b1aee1a4c14989351136031c6da41058f422d0c3a0920502fe146c08288cf20b22ddc6bb8935127230844718f2e9843146c0bf88cf0e82481482c8b771aee24d4474893916e6353c3ee87a1168630843ab875922223f544f9882f112541668769058a223233c40f881d11c6224c49a95d9188215546cb9059a392396a082c7410e9a1e845f392050f62201c28d875720b2238c45d89351882041436150598e821d343d08be7240a1ec4403817f0a361d5c36181051912444447687dd0aba4162888c17f0a361e845a191471fc61d043a68be70f6a48143d888070eae1d647ea9110a28f52345bb8d772492437c67351118d86442c0828c4118f624d449c89f311d220bc70341058286150458190b7020a0632885d2791a12107c4638ce7109616cc1878cf910520e9420a91099bfa388a87dc6010d1d43b625b91e0a1d305fc3a687411882365c2d1859f0f42130c25b8507169943761869492a1b7168c2cf84c3096e141c9958b67968a2d9c2b750cf861a0c3c0078829115e03825f6cd091ce90f4683b8bed06720f4420950cd922a063c0c58079218f04e4670498f904223a44c7420782861b0a082c20700260a3c05c8104997b16cc65e830d21c539ee0098e71831a1b0a6fdc1450d85) (ReplayFast.packedGroup 6 0x316e21b8c5b1bc2363c1bf809514bd38f63258b5728e60d0c9ca4de1886e316c1c34d03a762308463ac18b031e04dc66942658f62099250ec41f211631d234dd179001d09965d0869b09821314261846308c212cc3bf8265143a32746818a411b1e26246f04d038f7a0b743bf8c9d0476017c0de82dd119a38f461b8c351efe392c1e083c90712038c33085450a22340c738840b0d7539c64cf93cc9a0723bc2148d029c7b37ec35d4a1d8d36099446684c509861dfc5d084c108c6119c2598e3d0f7a0b4c7388a41060615742cf8b7316ee3dfc6bb8935143a03ec1e44a1d883e422c5af800b0746442450e4e7185a623343bf86b31ce215749d9859f00d634e45b98b771b62351c05a8d4f1aee04ec07a89f3126a24e4670889f229139c63f888189c7b360c52087bd17bd360e2ae88ed0b3e35947d74bdf85a654fa132cba10d361314261846314ae29a44838143183a09925d0c69b0982131426184b30f62360c5348a57120e11845d08e09070631cc5ef4d838f621a6c26084c30966360c64e957f1bc31ef41964d838d3612cc26184c1098a1ec43bf82c71c1e360c07c80fb16be38f42948e23273e079c05586d724b5360e34d88cd0f621314261846308c237841e48f7f186e24d46c187f51bf61fca6f0c69b119a1ec426284c308c238f46f08f41187e360c49a4e3d8d3612cc26184c1098a1ec43bf82c71c1e411c3de8b5f021e07043584de18d3612cc26184c1098a1ec43bf82c71c1e11843de8de11a35383e04a81e5047137865af85291c464e7c0f3806b0ae6496a68dd1d302e6346a6c1c2c70efe1ef440c8a4111da23bc6014d1b82da2d7a685c1791226498a34dc46308c212cc02a84cb098e1a6c3d8900d14b60b346ad82ad2702109c21f88cf01f60f247bf8c371c66296c3fa87bd1d5d1a6e02a84c70996118c259869a98c7233c1e44c1d919e03ec60dc3c920a2062a34dc7b10f7a296c16c8fc518360c0ca3190350d361dec6c7469b80aa021c466832b06ba1a6c55c80fb2411306e52d82d91f8a035435d4c0382f21fcc8e94bdf88c20b1c3bf842b14ae2b1c1328d8f1fa20cec256825f1b522492420c5bf10812e26ab6859f0b461544510c4c51cb5286e2f6870d0c55183609180fb031e2aec73f8d5d156e392c6c08ab919e205149aa8f0f0c1a170450d8a210c7a1e5c34885f10bde208453f8a6f871a2a5a510ce4b1b02048c8e286910c8228849c687450e36086c26884c3099a12dc325934b1ba2214c5434a218fce3b5caf0855b065e0fe250dc14501f6063c55b8e4b0c7e0e3c3c686911c2617b42ad87e68c1b1e3450d88c50c19286e8e286270d2218a43a28ed710a61f9c2ad83f891270b3480a485b8be218a23c2c75127f51d6673f83b510f6341c1b4475781fe29ba3a6c4b50b411d0601f8b351b2e0f241e285a30b3e118c00b80c10f091abe22290168ba304cc0c5816a8b0b0afc977451b81025142239c123018e44044768ec110122fcc5188bf51d5a2fec2a080870c56423c7349139031e02dc00f91cc818f146c2c285d111da1f4c23987570e9a1d043ac80c70d5e021403c806d14fe308c370885b1d2635dc49a8937105a224c428878f0d19216e06384730d5e01b403c85d102fe33845bb8fba84233d945e040c78422146c2c285d111da1f4c23980c70eae1d343a0875902722884035808507362f042a092d90316107c707885a873704e400286930d2a191405e8b4703162e2c7a08601187e0e6a108c51b0b0a174447687d3042205fc239874d0e82051450d855b1442004c2d08c0300da2dc43708d8114fe2b6e05d810490b7039c20f90e88d5f031c28d85850ba223b43e984730eae1d343a08a21027204fc56d8b911796338435780f301e21b22357c18f1f4e2adc725879f0f1e1abc42d4adb88e6146c51081390b0a174447687d3042205fc3a687410eb2314c56d8c030aae2f7c0c78fa7156e392c6aa87910f3e1abc5c44c038b422dc43c88d8297bf1d6456d8c5308e6146c51081390b0a174447687d3042205fc3a687410aae168c5b88b771c9635546bb8935126e19ac35787911713260c5064adb88e6146c510813f027208440bf80c70e9a1d043708d8d14fe2f7c6ce818f01e203d43e14a218a3616142e888ed0fa611cc0c68ab71e82392c61f86930d2a24d449b878f113621444168b888ba308440bf8473018e146c3ab87590e7628dc51094cf0ba2361c4ad8adb1b3d2d0e0a28c631d452b6e51b8143028a567c67c8d0a8ba31cec3ac80c708e602147f3845d1a2211cc28d874d0e821744370806d00f229fc09c821102fe03943034a218eb2031c51045d1818e1d642e88a2193121b9485e95e68ba31d64063875727ba1d640bf80c7146e1ceca6784730b0a1744042851b1442063455b8e4b0f8e1e7c3c7961b081e1a4c46f88f1146e363c69284fb093a34046f04a218286051467c84468ba31d64063873b1fce11743d18d108423031c3ab87590e7612cc1088a370eea58ac6c74211842205fc26684730b0a146c3ab874d0e821d643e988ed0ba2322464285411d2635dc48a818f031a24d449b80b7105a19ac3578893183a306c5a38b7d0f1e216e300868c8d5f207c428868d0f1e36d22e8c51b0b0a23b43e9817f0e9a1d042e88e59141a15444e987910dc1174628d858511da05fc25b84cd0eae))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x39a45c6893724920db482f80e51176505a237c7f327ed0f661ec8123045a0b348fd88cf14b61ab402a808b111a34b461c8e7f0c5a18aca3c846e8b4f039c09c818888df048c6968c4116461504363888d29ca4b5c96c80f701e62e1c670905b1d5e207482386e70ba50f6602a822d059a47ec52d86ad0246022c44688cf1a5a31045918297186a35542a08c371a9e1d443a2873b0d8e4b5c6248c550dc220643e287f511da27345068a130926260c40d928c845b0154091888d02fe0f646c9822d0b4e0154a32846f1ca73d0461f92489b27048c045888d09a6364c76090a70faa2fd45f996111aea3ab451885ed0c5a26dc01187a126c5364e2698123011622343da90611b263cc41438c4118c22e344f889b6850f150457282869b272fec5fa85411d5a06340c78e690c5a04d493444738fae11cc4b98f6e845b01541ec812302fe022c446822d1d821f54404961117f62fd42f685ef15ca3ab4839862d1b260b4652182d09b2720245f78d5517ea35dc5fd8ae511da24bc45d88c71ca6381c37c8c51043a260c2638a0d139e192a116c05507b2048c0bf808b111a41841168a431ee20b9429a422d8246223404590611ed61f5c5fd8bf5045a584469785411d5a012c09a818f24d218b25c0c31f204d0f6602a817f0116048c44683d911be486c26992170b0241c476082c911e210b40b38fdb17020c746c9507180aa41c4091521780aa05fc90b8122a457418429a521b87b2048c90d8a4324563b0447882d0a4570154838c17f01162234838521b87b201540bf808b0246223490bc8ed1d8241c67f290618f4241c25c0c4d30246022c446821d0436073415b87c51e623dbcb088bf517e61c7424c85f11d5a28c40f1862d20d24d0c568802317010f66091805502fe022c44689372202310461c8c3f0a822b945918e7f146235ac316862b0f6a1c5c3c687ad07b24184760914f031a39a4838801f016e3922830c123111a01540bf808b0c561c5c8d58687083241821ecc4d324020f6410e5061857e01540458123111a18b4377843915de0a5c24283d920c20852237c1412ba607bc23748459c1e352a240c481108a25b2906c88921ce310449c520997362ddc6bb8b8ca3f7296c7b851f7883e151c089845b09da34e49af51eba91a35946964dbd89a222246de51e5a7e24dd4ab78820a3c7031c40e93f1117e30dc6208c3f0a323dfc2a08ae51ad61f5c94b87d30f9e390c53186f5053a4dc426691e100da01e46708307072a56028f0c0c7031e063410a80e7008e05628e0c9371f4e310461c80e70a8239fc7349484a37f23844738e0690df0cec43751bd930e26243074a1789e2116c3fb86e5221a257c5a48a1713853e7602f80551f3a34e4490841f212546d651f89409f3b24845f6830b08b6107c7ce517993c245d658c822ea2d335cc7cd87b5228f1fd41638a411f871dfc40c4e47a4f2498a710d417126d37362d58cd9ac26570c6fc4b0188d2008472343d9a07a1be46e642e9864201cc1b54185810a014c0c241ef8a1e07bc3de82e883df23c428786ad04d623c447781ef0a1e1aec029805511ca2c04710888d19b20f62710c50f1b8323c43594b0180aa02140a08185157639fc1da8d5d11de23c43f888e511be28cc6e08b011c42222c66c86b29c43256cb144cd9810a05040c28abb1cfe35743ad84d3173242bc0fe8d952a4d2c0647288f10e761d943b184d311162e640fe8d952c4d23664ef8cd88a1f23c4915805502fe09aca3287b5010a3d0461f81411a5e1ebc3e587d1179644949fa853684d707bc02a88ef11e2237c2c087fd11b228cc72289c912de0b24166817f1f8612ec445826a897723bc47887fd0b02237c1ec8a3284d7021447788f10f661e8c3d7826b10122fa4385871b0dca579c2698e21136909ae0428bf117f615045728b23031e06347fb8b0101ca03c413583ef07d204f425d8ce10a1e2d2a7e1c05503de23bc2c08e450f6a0b320f7c8ef03de2922722c8ef11e21ff446f88d914663e1c722800d02ea4d9c15a4f8785661484a604b01831e063407883ed1f0e44f226bd2491f86449447788f109ae45a415f85810ffa2c042378133227a0adc008800f03e22bba237d12522d201542378beb11de23c4042818d1a5e2aec3d8878d1cfe451c3f4888d22d71c5c315516980aa02140a0916380aa11bc3d091bf1a5d451e4788e149f87015404292491f86569c49a88cd1176339c8b1914717f615040c681451c29458e49a88cd2b4e1ed435f514780aa1afc23788090f1a1eb470a87cd1795135e47886b3111a135c49c513da24a23941a28137027a505a885c4cf096643ec2678a3721ea4e3c26784b3146e361287dca3713c22d2285ec73b10122fec6cb948d2219423e5ba8b7716f239fc6bb8d6b0c5624dc3428808a0e3233ca7289392af6039c6208c390f5a150473f8e690c5652149d4505d899a523482e86df2ae54176045888d099a56eca468b751aba0ed473f821b1b4e18b431580210df2174c38f91ea80b3208c20f830f070e0dfc2d98059024941465788f7f04de0f240d283068af7404c4c5857b1a91405e170843f0b714056aba8932a01b1f843495007858e293471a928e9e9b3d341f983f111fa054474f45898a1203142c4490d8ab624327f4ccd323a11e5e3cb86e09e2f44f47114f0f85764e7a6f0c5dd2b45) (ReplayFast.packedGroup 6 0x3dfc03580eb00ee020c0d0859b02661534545838d1dbe0f02545d2a5082e37641e444bb845a12ec363483b86da0dac2cd82f3091e2b8a25dc22d00be12ec3da87798b1e059c1618d310df24d5c0e09403176e45ea37cd4ab23a613c4a0144bb9d82008c091888d119e24e46208d97187e35ac25d46f78bea1a4c2fbc0c1016e0f122fac0bd01920f1225dcaf325124812116c4bb045a0224091888d16861ab225dc22d0efe17dc25d86ad0bea048c01188cf0112223449c8c410a82169c6cb94e51ce6489c95145f7845a1dfc09180230d5a177c2faca412965177e44688ed126e453c62080e501e2159e2a08d971ce64b1a25dc77f058e14a47118b19273e079c1bc81d5273217d4007422d8112048c011888d045a2d0c3da84bb119e24e4a728c411eca03cc2a08d97096a13040c68d3f0acd12ee0118123211209ae8869397024e09ac2ee9399037a11ce14f949684d70aec29d8ff4845b0224091888d045a09ac46790611272539439e874901ce3b82135c26b0f6a0a1e8869397024e0aec14393570382525c1518ed8850f0aec2c78e2303ce2032116c08902462234143826b0ffa05e42c780890246223439d822d119e1ed4a7282bb2b462bf48e994ab01c64e6c007895f0bbe1c2216dc3b51cfe53241b480250c5109ae0918023111a09ac3e988ed220224dc39e8c4121ee4812135c123011222341358287a0c208b63da910d045909ae0918023111a1cf43a4826b119e24e49488c4084d71cec3da822d824e15d4a4b939b0d6209640078e231632079c9cc4023850e1b1c1438ec104d6015416d84d30eb608b40458123111a1f547988d7517ea2fcc7568a31226226dc01186f9107611b48c4428784d6015416d84d30eb6022c091888d050e3654a32958d156e2aec6c08d5d076a39fc10e836d2272417c234900b0df2174c5bf8b85082e37548928cfc850f09ac091805505b6134c3ad808b111a0a1c0a1818d157635741da8e7f20e608741b6836b22723bd4a3c905f20161be491142878d5a09ac091805505b6134c3ad822d011622348688473124215fc51e9023050e26d44b78a330f8a580c2af957b10ae22fc46585f6850f318462f82871ad63cc2135c22d02460a741358ec111e2015416d84d30eb6022c4468f8b0752310461c8b231cfe28c489889b72016009425d426b845a048c14e826b14aa0b3437b85810fea14dc22585b9202614e42508f871a4d1bde091805505b6134c3ad822d011622344778f8b2b4e310461c8b231cfe28c489c905f136e402c25dc46b0dee462221dd18712a909ae1168123053a015416d875b1e9209ac29c42db845a01540458123111a10ec25d8ec120461de406a9071081e250c54c86c700aa054c478808b111a05fc3ea958d2a2a2a2c2f782db296a24cc4658e070c96485e9c5927f062d0b6e6208b2315220b6c89050719d82048c47886c700aa05fcaed4779845a293c3bc95e7081e4d5c4fc857a9377293c6bd89bb2c591de602a84bb0d8e10ec0918ec111e21f4c3bc44bb824610ec1168a4f00aa408c22584bb1126187ca3285ab1e82336461f83a88977408c091843b045a0154045888d02fe12ec30f9465028256342d58ab715763d0466c8d81076a39fc61f88f1062e0a5c316862b296a24cc325883720b717bc70344bb80aa05fc21d8123045a293c25d8f48a04708b429b4f49811622343bc95a72ba6453c61c813d026e39fc316862b003e1c5c480ca7f07c510ee1168a4f0246223421d8ec1085a2404170901119cb33942dc490182460a7402a817f120238062bf8a4f0ada404a480c8ed2bb510ee1168123053a0154045888d1202014c0c78ab715763d047028d5d076a39fc61f843b0a6e0a5c3568143296a380447687e5204624cc7a482eb0c5a20dc703864b204f09042b18292a0471d44091888d0116014c0c78f41187e52d455d8e7f02860ed455b8e4b030652ec3c7940c9c0315fc2078d219a2630c64f08d208877048c116829d00aa022c4808053031e3d0461f8a4f02fe0b947b8843b0afe30c26fcc7af179530c6ae190d1286a37e2480c22d0a7117de8688ce717f230c448087d71a5e408c1ecc0f3068908b611683d90d8d11be2fb862a87b308b409183d90d5a23c470043d9845a1b1c02a846f09a61d6c09183d9011622348138535119e2e34ab28c41187203cc2a08ae5164628c4772821d052e4d0c56481baa04f048c269875b111a014c7b095651f5242bc55d88bb118e21646ae8e7f1462339c8c69139136e2e148f8446f845a1b1c11683d908de233c8134b498a4a1d945a450278246223449c8d9398821504a7e86ac88df0f64091822d00aa022c44691fb05b2014c7b08ab915763d045788d5d1cfe30fc23790731fee18b43158053024653947d392491176215c7038ce70c962e1412087bb04de06942e9446f80aa0f6411691fb05b2014c0918f611e8230fc045888d0e8a0b64029812329ca492445d86ad21be17ec67343d9845a1b1c02a83d909a61d6c091808b111a11bc4678b8d188230e45918e7f14620dac8ab862d0c5641a44da93431d3a174c028849716fe2c3c19a446f80aa0f64269875b024615f411682cd0116223429a8d9315c2317410e821b136a07344b7846f204e29243fa8f871a91409e44688ed04da453a6c9c4d30eb6022c4468da11aee2c7c7568f610832)) (q (ReplayFast.packedGroup 6 0x168a2f4c0890046012c2678123111a1ab43aa923f0b462dd45bb8b79076a39fc6d08d6b06da0dac31585e908311a26044888d16ea2ddc73f8da11aee18ac20c8689126d286e51d94b28bd3202482f8717016e1aaa25dc5e90d8e17a4760802300961d5425d87d5194112ee0918023009617a476087b50eaa133c44684bb2842310461a8c391646365c7258e7f146249742cd948d28f2480483489b50a9a156c5458e5b0c96315450d80831fb246e250dcb09111a3744184814b06ce563c8af44bb82462234011804b0bd21d5476084bb143529e60b394230212350a50dc11d1d82048c1f08b9b1a622ddca118d77119e2e3246ec14311c623a40c68e53104117a6011804b0bd2048a3bcca1b14f117a604484cf111a48fc5cd8b7516ee0ed46d08d7706da0dac20c8b8d24923f2400e8049016e2f122d2d04723a50f863e988ed220108b660088dc8097012c760822d0246008c9d683e100963b0411681230046223421e8a372b86103cb0d8cf913f20b6c6848eb1228220022b3c5ed0bde260a1f0c04b1d8208b409180230d8e2234b1187d500be233c49c957b18821cf46cb85a30b3e0c94260854f256d0b6e6848d20809708b4044802305b631045ce804a85b70b6c11680230a82365c20c859f0286152c2ae8cd880970b6c11680890246008c44689370096103cb0d8d0919b2050c0c68db11b4215542a78b7717ea168ca6584b31cb60f84a5c90fb1a250f8651b88df0faa42f487d94d723ea28b2025c1230046223449b8939112e02242ae8d4711ce36c460f804b026a4fd49d143258aaa1d3216dc22d0112048c011888d064a0f84029818f1f4e53941528eeb1e82233c45d88c70a9e130461f82db1cb616921f0c023045a02245ce822d0ace364c2b38123004608b41928089111a24e492483e11176153c3568143131e0634a418e5a8b4b048c49c92491176263c35645678246008c116888d0b4a159c49b45a5864a310461f85411b2e35ac20c94cb0b3e0a2c2a7935b1011159e0918023064a022444689392492233c45d83e10a9e0b6c26094cb1dd62dd45bb83b51b420db47e48419003a0d1467342db811222343258e5b1612381c42c885705b62aec20c828b240a1cf48f743e18246008c44689391176233c9248325011236c42cf82a5026a04ec5ba8e49076a007400f83690eb25732192c089111a155425a85a11e122dd45bb83b51b4235dc1b6836b083224e49248fc9003a0c9409a8bc4845b0f847608023045a022c2668123111a52345ba8e7f271a55cc36344bb81162234063908f2919112647785e887c308b4011808b099a048c44692c5291a2dd45bb83b51b4235dc6d3836b083224dc49c8fc9003a012405b889710723a7a1d4c897282d08b60918023045a12ec76086c707c2169439383a9188230fc6cb8d6b24ba168c2cf8af3098215348f443e18246008c11684bb0d8e0b0c02f8ec120c604742b3844911e20ea46888c37188230d461c848509ca3dfc5918a911b2e392c6aa8e7f16de4c2c13f94870f8a0704718935703423bec48689c500d6350c5a0859b016a13043bc83e107160fcc1a883c087c322345a292a5189a0da41e083e123291de64788b41111a22fc465877918be0e2c1df82f31e99317e9528e808ef30eec1f98f4d2106007c4ec862d0c521d248e245a5911a23b43e989372202310439e8d97251244822b3c16705863b0483187790ace344429684e506f20d3c99385a4897708b425d80230112048c4468b4321122aaeb0d925919b112ee1168023024612ec8a386ad0bbe159e526877f058e206482381c12002401a25dc22d09762aac1168023024636542b38a372bce570c2c78c5e8acf22344768937229e310407980e70acd365615d81791a2214b427281e706f235d61a7910d0b49317e9ab8cf923ea28ca555c22d0046048c36487270976177c35644bb8e4e02240918023111a177c25d893929ca310461c8c3f01ca15046cb8e7f1ad635d462f4727946e579cae1840f0b1e4d5c67c89f91d6112ee09180230112223439384bb18be039499f8fa71dd6155c2a88a0b09822aaa25dc1230046223425d8937188230e461f85411b2e39fc6b58d759cd24a249518749252e535a25dc1230046365444680891aea238447384bb0aa2012a6cac089111a1304a658b7516ee0ed46d0836b0092106225dc64b1cb612ec8df404b800202240918023111a36c42cf804900962dd41da8e7f06d218a4315883f0dd639726bac557096a0c9497d4c5f8112223457e8c5f126e453c62080f1205d317e2a88557011222345058aab0982532c7758b7901e235ac53f94d69557192c72d8aab237d2bf66d882a51533056407893d68e4f163c66c44bb8112223441b88390e4e18b45cf8541164610640248368845b048c011888d045a017c46789391882365c25d91691517008c0918ec111e22234467893918822a4461b8f7f15160e340a583c107ea0d447b24a8b8246008c16188cf1532047422486c7111a24e46208d9724ba3b044788c391cfe2a445918c371efe2bf469881a1026638c49aa8011037a4e4454584b32c7a51e257ec88d119e24e46208d9724ba23c461a8d551c962a445918c371efe156c3e98b410b364e4c26092a51cb60da41e0920507c30f84ac74a99823a008c091888d127231046cb925d08923b044788a91186e) (ReplayFast.packedGroup 6 0x3fd493193e310c6266a33bc2bb004641a48648d690a7e34443938c73066e079c4c886769ad30aec0918d69119e432485e80951a72352c12b86b108f6087c9a050bd89f20aeca0190bd0b1e4d5c37c50c989f20aec0b9816d2c0142f653287d311da4ecc39d85189ad3388c1bc910d1ad141a6011857520d2423e04a92df1a7141a601184f9057615d471a94149c4323c41fc859b020a1224ac44785810e3e6c3c2855b11de28bc75d8b71096e36c415288730776360409e813701e6472c1f94dcb818e021c091888925a213446af8b430b463bac00d8b7516ee357473f8a311aee086c665871b21f12f163e988ed235614645fd8d9720d12ace0638087111236f426888cb117e168c7758b7516ee03cc073878d9cfe36846bb8e691c420632023c0c7010e048c3c68ab316e62dd45bb8b791efe35746d08d771ad606340c7893927e220242fb80f322924a5c37a80469567031c043859f0b463eec7c290230aa2130c56b8ab30c962c246e58bc523c643ca6e5c8e1141643cc78c478d818e021c09188cb117e372c8348b7516ee2de46ae8da11ad6063c40480f301ce1e343e780470dea1e0a023c0c7042a478402393d6a0d322fc46580c7010e167c2d18f852046154426188210c96239c43991c09b97031c0438d2f1b6206345058da1178a2ddc43990231041298e04388cf11da24d462085411b2e39cc0c785a7244e3eea25dc123119e3aec82990691b96154c2a68a63027a0fbc25d9071920a24d27f4c8cf20a622243aa8e3b1fd2418275dcf9b11de48d21decf41187e2afa103c8cf17f62fd42a08d771ce606340c785a7157e24d407994168043048c063808720c20ef4439887f119e41a4838908f10121e843d68be90e361c5c10d84b709863aec0798021040d3aee01181bb15862b248648b0917060c1c75d95910781423e0638087119e2fc45fd8bf51efe15046cb8ead031a063c2d185f701e6130c3d087ad03762b0c564935d235941c606388cf042a41c440487a10f5a1c6c5f45071818e08545f88bfb1efe15040c6818f23c2011c2fb80f327ad372e8348123018e021c83083bd0b3e0a945ba8b7901e639fc6b588090f421eb45f4871b0e2e085410d8ebb0986372a834c123018e021c83083bd10e621fc467802315ba2b846ae8f7f1b423ab45ba8bf3031e168c40487a101e612dc26187ad17d21c5c75d8b7f170e4324aff43bd90e621fc06383bd20462ddc5bc8d771ad64fc440491490f5a4a5a1dec3bd1041357e3ad84d11abe168a71dc75511122dd45bb8b79146235dc6b589371272582c40488c713e21e843d6848ba95e26b2052c123010e031c052848b0aa6153471d8d2f14c61f1c3e687ad12ba2d3271dc54d0aa6031c0438123027a04dc1f7906909763bac71d821c8977031c04384c313a62d2c3258ce11d3643cc45d8519126a31042a084bb031d3a6e49b8fa71872007c74d506995c235746bb8b75126e24d42d1887f10e622ec82fc9d31041298e0638087031a34bc55d8da10f421eb46ae8e7f16ee2fa42d1871b0e2e130c10a86271baa2b0c81e448b9b6204f409b80c70b3e0a945ba8b791c9235746b5801b1012085410e87a10f5a122c9f240a5818e021c53287850ab612dc2cf8db1054a2dd45bc813d014a35746b582151012298c38d8ad903c5417606387d311da0f848d5851910fe21cc5fd88bb205f20846cb90238b3e168c2a889d2980f05e493187ff123e301a06dc1a1056a036c6bf500b85864cba803cd2f1e821f3461f95e49f8703dc7b08da11e822fd461f88090f9e57927a6c05502fe50423e4c8cf11de24d428c8c410f921f3c2a08e431df93a060b98339083e3a048454f49858e3f0a77dcda11aee3ab40c69439126d3b8613982329dbf13e43bf8e0e9d0313b47298e5d98e638fa729c4e109da117a71dc01b1c91376663981731ddd364e34589369ad30aec27c8e0f16be05b408447859ad2031c043855b0b423d545ba8b770f921f3c6ae8da104361e149d88f209ad3031c04385571f0a3c247aa8b7516ee1f243e78d5d1b42086c10e8785031a011c00d91289a6333046b44d219ce64b64a424cd991d6317c3aa8889106e20d466c880922421c6438b89ad1df232ca66cc75511122fd45f98ead146232cc655871d1359317e47288eb1041300646389452af624e461c920514621c644d64bc5926e3e9c8808c4118721f3c2a08e7f1cd2063431680b707c62ad40ac45df87e60fe4060889d19a6452225dd20500361c6c10a43bd9176298c4708e3a809729949d9402382462234011804b099e0ef45e28ec0877b177c25d80230096133c091888d011248fc2d18c1f16ea2ddc1da8d7706da0ef449c4bc594ea1b1a2efc5df0d8e177c76080230096133c091888d14eb1d542d18b7516ee2de45188d771ad626dc4da89371272202441a86f311c61f1ca57468983824d5a2efc0230096133c09183ed0bbd17a631589b7136a17b4235915e883355d4ad343ed811222342d18b7516ee0ed46d08d7706d610641f689368bbf008c091804b0bbe1d6c53a948d1b7a20dc344905d0d59177e04484bb0046012c2678123111a17a454585df1077323450d45df82462234011804b099e02242f484bb0bbe44dc6208c390a822c8c6cb8e7f06da0dac2cd848f0aa21b241d891570b4e0bd472d883b170e3e92545c755211e))) (q (q (ReplayFast.packedGroup 6 0x1f4038873d0e92188c37f89371272232c35846ff81ee30dc6208f7f0a82365c0c585a30b3e121c2a88b5708c60efc0608cc68d6346fcaab46898046107c2f38d3902da0e8c089852b1cbd179e20f853d21d1177e3da80208977477c23ac12524f2101620f92631236151a1d4c30b083e0e1a052c5410e82062a010c0210a7202940108055010e0afc0118123075229243fa8fc5055a1ab440c8aef028a23c439d89eb08ea22248a98789188230d461c86e70a82392c73f8a310ef2169c0c49139271a18ac34980f30f1e512a1d4c0a5004201540438123075223bc29a8aef119e121449a8c37188230e47bf8541152239fc518840511121d6c89c862b148e1ab42d38f570be23384a9094711695101609183a911de008429a88cf126a30d46aa8e4b188215045778485014a01540438a5b0d5a05142d3818901e63abc3e290470d2a1b9c2f785f119c2374462985ed17ce260c96143a9824602940108055010e0afc01184271f8a410c444875b0a6a233c6178c37188230e47bf8d4f0a8239fc89c862b148e1bc435685a7271a17c46e8841717ce2dfc4e691f113e5029601080a50a71081e0a28f4c814b008402a817f010e008c0918207014a160402a817f010e0afc27a8eb5148641842928531206a17248eb86ff12da4d5c4128404840f048c103802100aa05fc3e48534840f008402a817f010e008c091802b014b2224915402b884e15f402a84f50a6a2bbc29285311bfa0edc7ea837f104a07fc18a83b3015a05cc2094021804200ac16080a5010e0ea410387f514761ab440c8feb0ec90ea6052802b0042048c3568087028a3cdc5a18db1031a21fc439854d1e82274c61f821f957e2082103c55b016f2abc6d840a5805600840918023014a222405b86c91a221214135855b11de24dc6208c350a822a446cb8e4b0b36131435681451eae04140968b4b071a2e9c669857301e638842f886910d2a1e540ca40b7804200ac16080230d5a087c3fa826b016e13b46998e5319721454159805d0442352ca4840b7824609ac711844d0fea0b0405b825f24b232e47bd82b3183205f46a582070d6109ae3fa82c109c2079c2c68c8d1019087e091802b004202943568c95187239fc61a8e4b1882365c548854111e20514444855b2672378c1fb859b0912131410f8f57071a2d2c72d8cd3031203cc71085f10c520f8c34a421f8246008401580a505821ab464a8c411b2e156c2cd84b31c46079c10f9047191a070476c421f8056029409182c114c2553a052c2c100461dfc76f84f91a962d7c12b86b108f607048238f49149a02942a28511056607a4103c21f0659029635881c104ae002c01184f91c46079c15982b10952036433a89c31086179a015c0210046048c0158dcb014a1b2429f8d110f0a49644c595e7146e103c9ab89f91a91029601580c7010e008409180a5040e12ea015c1230042008c15d802b11121d54517826b0a7e344492c84e103ce0ea44788b43220201ac3e28ff88753496415d8ff50ffa52942ee8d391ca109ae4448a2f0eaa0aec7f48e3b1c4634fc92f85a309c2079c2c684c51cb6300462f91010f8a0acc12b82751ff900ae0918021004613e401586c91a22121414c855b11de28bc7cd8ebb10fe21cc5b88b77117e36046d0882127622a0419985df07e60eec152402b804613e4091802100560514478826b0532388c4678935188230d42a08e4b1a42563c8b642998576079c2c6910d1db21a24406426b828a156c51787d30b3e36c45bc8623193d00ae01184f905760084091802b0ffa09ac2268299294a34e4a0194ab02ea580214cc4f924b202de0df908f1ed100ae27c82bb0ab623bc517859f10fe21cc5b88b771b0235546d08d77276224d446788bb1c46208424281e715022cac19983f907e604dc1ce910d2726383c5af87c524b50086091802300420a64043802b11121d6c6de84d11abe168c775801b16ea2ddc73f8da11aee44e4734818d126e20dc05b83a88057008c010802b1a22293427193e11d5d16966d08f4116ee30fc811893527e224dc4658873104100ae01086ad00460a6416081230b4a00ac666852914c619de3b2815e8b4b008435680230532048c0938a63077900ae010802b077b290423a402b80421ab401182990582048c531841f1c4637f41bc802b2922095ca7083cf061a438c209402b9c4637f429d8275005607c46ec402b866e00ac0564337883e0e1214cc299058213b46998e530a2a08a4a488d4b03ca376214cc2c1008e352c13e809526fd011eac18d390d6205b423d81c10b4900860918337010e0084023888909a22a2a023c021066e031c0438123008e081c5e28726840f19dc43f82070f422bcc3d68bcb17ce45241de8d20808f008c09181270d92107c711853b20ba37f41bc84e3131630342588bed23be105406b829f0532003c1e7827f00560df2010c3370246008c0bc80211112134455985a30a762ddc9318d771cad008619b802310c60084023872690c7049c29d8c06866f048c36c83368cef233c49c957b0f421eb462087cd0a8234845f343378576008c0bc8575066e14fc6888c7309c2079c1a78ffc866f008c33b83370aea05e43aa812311120aec4679061127255ec0358c410f8a365c8e9859f08f23d7c651854b03ca52aca528d4b1d0a003a19bc1790576388c29d833706f2) (ReplayFast.packedGroup 6 0x39405f821f0d5a0b1c0918057111201ac6698b6b097631046cb859f0b4612cc25c856f0a0232349b443d7918e0f5a25dc93712722afc47488c719cd087e09180571112008405f86ad016f38dc62085411b2e39cc2cf85a32ada1544262864b16960d240c581392649015e02b8021024602fc0118475043e021c25d80b701ee4a740c782a5090e130c7a0854d0c9630fc87890f2816f008c05f802100ae11d410f80870a7a02dc2a5855b2bce016e0fb805a8977048c5178b431555087e52684f9043d11d6091847516ee34fc2cf85a322d2154c26189d30c962d2c0e38f41187e12ec43f90f318be406a25dc9371272231c62f44759b4235dc0e384d5229222ec87741c7a7620d2463a40578042048c05f81c700ae03dc94e818f054a12cc2438ab91e823dfc61f80c5119e232c393855108ea169426191bf0c9511d6526821f9e923a3482340c5890e24d449c83c50792228c28184631e45015e01180c50a7a31cc23a81230e4e1a2420f852b199a117c6fe94e1061a3f54056805702e622c2062c475038e00840918023018a087c25d8cf9181a01640718eec8977163c20f84ba843f23b410f80e501e2177c6208abf126a24dc8a488c710e6338441089151ac6408a10fc8ed1ec23bac1528fa71e8212dc261855110fe21cc61f8e5b043d177e2a08d971ce61ac223ac023083e071c0bc847501c6049477582a5067212cc2a5841b00b21ffa23ad279180d0316011841f004202fc27c908b024a13e43bf841f143a49e40b683a318e6104c062833b06e616ca0e3c021017e008c091806b010e379416384f9047255fc0f391470d5a23b423a80f709b2233c52681c70dca117c4ac85d3abda27a226cc779126911d6011808700d602fc6f280210d1203161638edf024a13e411c81e726d20cdc22d83a10676097c8fb84750822433a05fc021024602fc02a817f010e031426c88890ba603dc7b08abb1b423d043d187af1cfe2fd461f862b1e621c5caa245d3804202fca1544d98246031405f8055010e05fc01084d90f6a14dc55580f7028a401c7b044d98246031405f805502fe00843da8fc30a6d031605f80212c72048a05fc021024602fc06288890eaa28bc26c8b430ba604f409b85df01e23a6c1f782a48bbf1d544448ce114fe47445c98b7516ee2de473f8d771ad618ac49b880910ae1c5c30145d3831a34bc55d87a30f5e2fa473f916a89b31d54444807100fa174c26c80e5026e4ba40c585530a9a36847a08b77187e47442d1893712722e442628e5b19b1136603888890eaa01f42e98cd314fe47445c98b771aee24dc66c8938818b02fc2ef8021018a021c0638687155605144ae8f371b6234bc25b9232818b02fc2ef81230042031407b84d90d0e063c5558ab71e82051433f44d98042031407b80bf0bbe048c01184d9155605147cc8ab71e8219fe7258c3f2b1e5792062c02309f202fc2ef8021018a19fc343c55b0b3e36c41528b79027a04dc0788d6b14fe535c3e79120818b008c27c80bf0bbe0084062867fabce28dc5de45d391e23a8c8808c410f9a15049dd8f98818b01f4091855b145e23bc2cf887f10e6188c5b88b7716f236046bb8d6b126a1e8c404822d0f5e1f3c44e8df717cd02fe01080c5017e021c2688d5f04da3baa05fc0c50eaa048c44480210db203dc37f80bf031e53943d187af1576368446588bf1cfe2fd43158809238a407205fc02101ee1d540918889004601c403e80bf0ba644047a387cd0d0e04e448095be8ba7222453a84c5097203dc3aa878910121e8c57987af0cfe1a2c5f386e121a6062c6e88e5b157214142818a96817f01f409180210dfe03dc3aa88890bbe02fc49b9101186e310461c8f7f1b2e28c42d184c50f461ebc5f487190e2e26b42e995be817f01f4038812300421bfc07b87551112177c011878910121e8c3d78be90e321c5c05f8c37188230e47bf8d971cfe28c42d18cb3135a13142e9cce3231102fe010812300462224038807d0f5e03dc2ef956f127222fc21d85410316505c06080bf108510ee3aa812311122e7c6308cb3136a26b42e984c50875210e57b8b3504de0efc2348aca8f1303dc5f88bfb17ea2bc47bf85411b2e35dc0c585a32ade24e426288bf282e030405f87af077e2b2c137451d82f224843fe858f08363a0c19d8dfd08be278428e93d514691bfe8ee86fe8db3177c062802102461e24011853d0db220de490817917d91f2671f8e5307091e260118755024622241f081790dfe237c3c2c53d24c51bfe3aa8889126e440462087cf1b2e167c2d1956d0aa213148f440c58bbe008439380c50f0a03dc37f4785818e021c7b08eeb054a368425b84c30aa22fd45a587af2bbd1bfe01185df0a7a031406380870e4e008407180e501e2301c3e991ab1a5e2fec09f8d970d6333847dd40c58bbe1c9c091802100461a2407b84d9253a063c152848715723d042a88af11efe30fc5ab93f108c611941df826f0f26031457644d981ee01c403e86b109b21bfc8a493f1117e1de237fc07d01ee334c3d7929710122fc45fd8f7f0a82365c0c585a30b3e030424385511a560efa26cc0f70dfe136449c8779814a310237fc93722021f3c37f44d9917e232c07b88e7237e20846738b5b14fe1ebc94b880917e22fec5788f7f0a82365c0c585a30b3e02fc060848704de0efc23484d88d63)) (q (ReplayFast.packedGroup 6 0x86011802109f23e740b88a1c8043008c0918a650b61007e04880550046008421f86c702fe0b247608123003e0a7432b909511e2293c3e988892201007e04880550046008421f86c702fe0b2476081230d32222436d85a52842015c61b8c391efe39fc51887b50a6a1e8434381a100d635fc898938d0c563bd405a86f128962f2c2e3801f1186339a343c889284230dc4678c391cfe1a245188c351c9631045488f7f11e204cc718958f002248145868a7f0d0e0e3422884bf078233d41834687950229fc1c685f507ea1a442f783328b4b048c01180211d820244363869911121b6c02a817f059215f40b385a5186e30e47bf8e7f14621ed408e868718762bbc467806b1afe54643d09131271a18ac05a86f1003e512a36dc05502fe0f8234cc02101220b24011843f09ea398c0108ec10246008c048869911e21b1c02a817f0fa6581c01080911fca1b1a34cc6c702461ed434c46b1a9be19f234cc4f50f16290c164857d087e14d429285311021015e01080570d8d024601080910d8d02fe6468e0e812300847608123012202fc44486b084ab37f433e40bf812202fc0108ec102460434af3840f2c3628dc9ab925913f258ac6a44157ac364964af39357146e103c4fc91f51a91043606387d311da0f848d5851910fe21cc5fd8bf517de365c7498d551f0a408c62a88211132226c50686990d19024609180bf00423b040488889021a23c449b8c41187e365c6b581570f4647445798df882af008c0108c9d0586418c688852d09c23c3c6878b6f24061c94985410d824602444448023004232741618ec108523a24086811d0672079453a84b31a82383c0ab837c812302fc0108ec10046095404886db0ef33e6c6b691aa8db7443436d46ffa0c64d62048c255004613e40108123017e024464e82c30e761cf411c90630db63e6c5bb8d772bc91b6e1618c9d09f208e483181e70476579cb0d9357006e0e1c0cb8cb8817f008405f86c68db323c43258b4b153a2f2c2f6862b2b7e00640468ce10543010c1fc40bf824602fc44480211d820a84358c4d114e91a2603a90a88d0f047c2148167057a06847118d7f1bfa0de491042a1817e048c44480211d82008c02b8e892842310461f8d971ad61e84150458d92921314665408d807e006404642a195e6491205fc021017e1b1a14fc93501cb4c7462040bf80423b0409180bf11e216344678935188230fc6cb8d6b053e34fc2d18af301c90a7e091858d017e008476088f1119e24d461a8d551c9631046cb8023193a13e48b4829f0fa61e844868687138a21fc43989cb19ce2e9c3d6963706c10a7e161811d28060a7c92c81bf1eb60a84a4b429fa6ae04741618fbd29560a7c71881bd292d1a1e0918a2f017d16c688693b28b1b048c0108ec10046017c82e87b500be047c15e8e2309c616344c584eb013a064c6bf8257056a4d5c73788050e02270a275c435234e0682072c9d3240902fe01086c70042008c05f80e504aa1ed42c7811d057a30ec6bf825709d611749724255804600842148e8909f236ea072c167023e303472340bf82460084760802320ba3a2402bc7b50239008609185b1017e09544448bf700ae015412a875b024622242d88021010e02fc1668023188230e42a08e7f14624ec47b0818d227218ac07280f101ee29fc1568b87149247c44d68973028a473233fc2cd126e24e4477867e84ab048c2d8802100ae015404380bf059a008c52d86ad055a051447880f7031a3e9c55c8ab715763d045788d811aba30fc49a90f1119e43cc809848504aa3d5c33b425597c62bac56a802100ae015404380bf0c96069c13787930f7e095436d8751000a47fa33ecdf3082516c602b8055004602fc0dc875b02462224213857d053a008404382cd0cfa1a1c62085411ec2063407b813329be0ab420985b11be51a1e1668e37127219fe52488cf055919f62be829d00aa021c0bc85a5188230e42a08e7f1ec239a40c680e51531169649b893911be233c60741b9884e15f427a8a5b1ab5015e05f80210246015c44481b9043e31045fb421f8a82365c0e3c1c723a106e609180571112008401181b9043e021c3ad84d11abe4a742d18eeb034e2dd45bb80e51aba39fc6d08efb0a7a086c3158e6915fa20dc38f8ca8843f02fc0dc812300ae0084356883b016f222405b41b98246015c44480210372021c3ad8dbd09a2357c46388bb0b463bac0d28b7516ee03943c641b98246015c44480bf043e1ab42d281b9119e24e461b8c411efe15046cb83c51a42167c2d1850316d212e42b741b98b4a02fc356812300ae22240108023083e3a04092867d1f4e063c77582a529ca237c47188e9157212e426288c716aa20845788e5b080a037c5618505074609bc00787bb002206e233ec023017e087c3568e810b4a163c3fa82c700ae008403e867d186e310457885411b2e062c2d181330272131415a9325047a2b2413787bb037119f603581250046107c09180571112008449b84bb11be334c20280df016a11ec78d830b074a003c19d85e18076178441445a5817e087c356812300ae222401080e501e2169433f8c37188230e46a785411b2e39fc739818d0b3e168c1a4841709722dac5bf856f0a0e140c1eb8d6f1f4a17bc33e8ce7117622aa33fc0f1024624e425d88c7170a0d2473985f10bbf53b455d45a58042) (q (ReplayFast.packedGroup 6 0x13141828aa3268606d22e5c01f0286048c01088891eea168c5d28e07098a23a42f78b4b126e310461a854121ce392c0c6869119a619140ca40b9824622ec46380211112007c21e81430b3e36c49748b7116ea2ddc038807d1c0a28c46bb8e49126e12ec05c88e905261f6c3f085cb1795122e44487d50eaa122c880957b1eea238c47488c71c0d11d635684750046048c010848b0b3e168c2a584b30f6a248420f853b1c462fb46fe8171082a34e42f0c3cf06f9122e3aa888916ea2ddc5bc8a311aee35ac49b89390f42202446388bb0f5a27c424544758042007c8b986ac80732f9c32581a916b1008600f80210ab205040918039260a167c6d880f301ce2dc45bb80710bc229fc6c08d77025a452449c89371196317a01cc01f00421e2401c801f004215640a0812308ea4c142cf8db116e201c403e8d8115b6392201cc01f004200e43c4cc1f260900e600f80210ab2050401c80871b6100e600f80210ab20504091802308ea4c142cf8db10d5a2dc4038807d1c0a360472480bb01720fdc1f88f01051a23ac3e884952479008601080390db7579cae1840f2c3628dc6848cf90dca27e48a04699868a06322d8d5c32c3616c201cc0390246007c1ecc55d0b3e1a645bb88cb117e35dc1ec856d99ce45248404057818e421a01cc01f0042307c01c8143031636845bb853d0a56117c2cf8f910a9628dc2b64039804214f400f8c1f0072021c02b8d470b63584c7cf40578042007c01180592b86157402b4039804614f420f801f09f201644d380390a56117c6fe94e1061a0f3c827800e8073025481f40218246007c01c88cf0042021c2d881431b6206342aa854f1b423d045bb8c3f0b462afc49c84c31e4500860108123003e00e446786991482008c27c85b10db62ae46d08f411efe2ddc61f859f0b4603140298bde8db7007c0a1877f004613e45208f59031a0b4c035869d9032500c85146998aba167c5bb8d7727e224e48a483d98bc2351c1ec8db08bc301f4669834501ce4ba201cc123003e00e404385b1028606346d08f4116ee30fc55f85e1127221fc43986879042193682c86238a9e167a2f0c123003e00e404385b1028606347a08c3f157e36845bb90ed118e167c2d1854f09864164325882121e6432a2d8c0210d590ea62ae8c8684f30dfc12dc3cf1dfd015e2598ccd1e12014c29440398072096c02b801f0046048c0b78c9300d6129a12dc01f0072050c01184f904b6287405a81231176015c8a4855d19a636c212dc123003e00e421e80578072008c27c8059083e007c67c8057012a34e409283a32126037c0484057803e00e401184f900b2107c02b80910616044c1be833902f5024667c841f1a1217f40bd83a301b2035c19d8dfd1052279422f40578046016467c85b08073008c27c8059003e269c20f80570046107c01c817702e209e409292748073008c02c801f134e107c1d48e750a223f52010c123003e008c01088cf012200e404380c721a2418443f831b0c9a228c34c80f304b6114c26186230b4608745b984690bc1096e12d85550a9e37543258b051dca0c1c2f08ab88c9b146449a8c410a82365c0c6828b0b3d188e56e8d5d1efe2dd41e090ed1a56168a200c4ef1e360e1c19d831310510c6e439887f21e643fc28c87cb0fa23bf201cc123003e008404888cf0046070c49c893510fe00e455f8d6f21e60c6c3118cd301ce421a18dd3c921a100e60918021119e008c00f8091038624e4439887f126a248487f889511461a64079803900d6025469c81710c9a0c6c1bb840108c2096c2aa854f16ae192c2d18d631dc91006684841d0756151218dc1711242233c101845b08c2285c35491bd04b6152c945425b8b3e36c45b983451efe2c2cafe42039a123a0c20d83ab181500e60108123003e233c0118091038624e449a887f10e643fc451869901ce03cc071889509f21ed4343831b0802080c0b88403001e32d401c869c8407008c343892104b6285c36d86a90c9a080a36dc45b237a4a2a200c54b0802167c65a8b7305de17867bf83c084b71a1c49084f91a12096c101c203001d0c6e4678935113e228c01e833919c232d462382ef07823dfc5988b7318f2168c4f987ad08ce254a101c1bd04060cec1b785e084b7002c326825b196a0c6c42386748d330f145998f7f1e8235ac5b9818f0316167c311828b10110ff601184f9003e003c0de92dd246d096e6fe83fd08be096c0704687924213e48458385070e0cec414831325ce05c427c83850676422c6848fd51d06171e1d583ad25ce20a20e1c8cf186e31047bf8d4f1b2e168c2cf87a10aaa153c5ab846308ce0f041e489f32b72039c45381c28123233c2ae91bb0b3e1cf43a48b771aee1e849f895e3127100863da801f0042021c06390d10046024449095eb0a7609e45f645b187522fb2048c0c72376007a010c123003e1ed40108091028616c43da8023094f049c20f92790b49024601184f900b2107c00f89a700ae008c27c827901223e7213cc17702e2003c711830d1bfa5382048c02309f2016400f89a7075239d471182792376129c39d82368043048c00f8021028602442d8c06b21a2063439e87491e821e845e58be7187e2afc87984ba8123008c20f80910b4b14a47ea4091804613e420f9541003d008601184f900b2107c00f89a70042015e69c81712125) (ReplayFast.packedGroup 6 0x3a4c3ea854b1fba284c72c8461139611d2081c059119e008402a801f0246021c140814106ba2ae455b8f411efe392c61f82e71d9223c443f88730b86040c02987bb270d040e0818021004604340918059119e0a0400f8055010e05041ea84f5099329245a4443b8e761864ae7869487ab2224a7342e78d5a040e0818281821a048c02c802100aa021c00f88cf0046109c2bf82e722a2014c0c78ab91efe0f141e4838905de0a04356431b8ea218645e5869111524522140c055010e063c7a08c3f29ca24d461e88df03fe0a0474142e78afe109c02a8087119e05fc3da90d120c2248418d88950a4a2bbc6fe90b0821b048c02c802100aa021c00f88cf19261ab402a8087119e05fc7b587d720c22fec5fa8d2f0a3221fc2a08d77026a04ec47093610ad9016601085370042007c02c8ec1021a04a657a80d4821b008c0108e4109b615dca6f8059086610ec33e4059804214dc091801f00420154043805906ba3d0461f832b00460f5464a84f51d6a14d417294ea8207048c00f802100aa021c1ae8f41187e36845fa814102fe1e8440487b50fa21eb48b18be709aa21fc879912520350166010853700420154043801f02460f540a182e7021a014c0c38ab915762bc46ae8e7f14621ea47208485020627ac02c88890eb63bd489c938d0d12460c094803904de17ec5c181a518a647c465640598046008426d857729be10cc02a801f00b2262c89d951f1bfd040e0298143010e061c3d48f41187e2adc6aa8e4b11da1f94a5d85c3020617bc3dd85fb220a28344e589ef229224ba245c649030d0f5617386ac82071d6c4448053010e061c55c8ab715763d045788e051aba28c461f87a92306132449788bb2bde0f543d4810316950f562b18241051a080413742e78f6a043629a8021803e048c0108ec1021a0b9c36388890faa1d54404957b22022fec4658d97079f19447ba42e78246043444480211d82007c1ea80210d8e048c0118021021a122c08f87bf003e1e2421a88891d821f543aa880917f62fd45f98ae51b2e3a4c6bb8a310f1a24bc2ce8ccb136a152c2a78835079e0b9c3d787a3102204cc0a481a100d64282408c6930d2a226cb1b43cf8a7a14ac22f8dfd193a394c5ae83cf2c751efe21a853d0a56117c6fe84b309a232741c2478d8faa1d544048bf51d5a2fec6cb8b0315ca10d429e852b08be37f4242888911be23a44768d0917da035c099899f1afe00441868b5d09a230243448f6f0b3a1e340d3894d042e19440e98c5113091e3662594f121191e26364848b80421b1c010810d1d82007c24581228c8b10d425984d1193a0b3c73880090bbf0c340de9432821b008408686c684b70e3c09692ed07810436010801f1d82048c08688f10ab2054c3ea859f16e22ddc5bc8e4b1aee35ac34a89370c32202208ed5d11269043608e86db0042007c0918ec10d8e04340cd411d80421b1c12d88cf02460084760801f0faa047478c80c7036a0ff643f88730a322fec4718d970d0d047601087b5023a008c27c8021193a10a412d801f059e06840b1815d2a820ff22d9d1a126c911d60918873003e1f94879914918a2192c5d3898313b217b41b0443b823e10d44cf809d29b9096e0108ec104b6007c2ac805f0b3e10ec5bc440b8fca102c9c985a8887735ac0da86c684b7008408f802304b6303493c8bed133e027418695c1067616ca12dc12300423b0402f810d0d8d06d63ea80b9818e2022010c01f004206d405c91590246007c1958889173e2fec6208c612ade43c47518937224a1ab44758b910eaa54ec4048e070f96582205cc01f036a156409180210172021c2688305183e3c2205cc01f036a15640918021260a167c0298c1f1c7602e435641b584b6008400f81b5188215046cb90e71eea03cc0738474836b096c09180211112007cab789371272225c0da814311d235bc7038f7516ee368496c8cd3031906d60918021111224e449b889704b655bc00f83d9036a43fc42b88550bbe2dd45bb8d971cfe28c46d08645031e01f43568cb3233a10ea322c1230042096c0da80f30d5a10ec3798cba8bbf048c0108889126e096cab78939112e007c1ec90ff10aa215c0da920b1eea167c2d1854f098a396c5a58c490bbe439c63086450d59177e5c1801f01e6039c66985df1dc919166608cba8c370d140c5425b836a008400f8c1f04b6172e043926484b706d400f8c1f0046107c0918021111214f429590e708be394c6208dfd126e237c12d8d09082a035c1e78d3916b9096e20f855d1a8e4ba4035813304b60df225dc4ed24ad06d609180211112007c18281b5119e483449c80f301ce31042a08d971eea11d66e880711dc90c1644480870eb613441828c4118c224e44f88cca860b13442a08ae51b2e063410d82851a6d06d60918021003e11d40a180b900a63d6490692e91b42231c45d85550a9e2ddc2e540b9803e050c0918021111202e49068939186e310461a8c390a82365c7258a311ce60634905859f0b4601f42a784c51c9202f405d81b5103e238c45585c30d222744846861b1e7226b20dac01f0246008444489391882365c905859f0a9e168c2628e5b18de30dc6a7843d0b9657cc1eb40b9803e050c09180211112008c46388bb017215542a785cb16e62dd45bb8a311b4235dc0c68937097601f447481b31c0e20843258b0d1292))))) (q (q (q (ReplayFast.packedGroup 6 0x23b43e987b5003e4b640c5818f027e3b3c26c8015002e22fc2978b7317722fc4640859f235615443d187af17ae1c443878a0d06c201944ed452f95e23dfc13783bf0f4614245764507803e1e0400d80230246067402587270b1e0d04227847507124b2c7418d4b02da0764239c00f037a11cc9ce4475919e141c96b8ab91b423d047bf8b77187e11d2283c8cf1892132c61b8c411efe353c6cb83c12996168c2cf82f5096a2d9c28389f30f5a254a265d3f5157e263a23ac3c10b460d7c49c434185761e0405584f91946500c9ab8d1a80970674091802300960d0423a91ab097a4b5c6d08b77251112f6374801f17ba2f943b086df0f8511d65fd8bf50a8235dc96b93f527e2437c41043418f42048c47688cf126a30fc6b58c351aaa392c62085410fa646ac96b8ba9240a1c443878a0d13960d82025c2bb003e1e0409180ab09f23c3c025852c8037048c00d82859fca0a720cec01f0d85006e0ce801b026605cc0b68167024a003c140828505cf02146d742879ac65232142c01f083e32f436890dc850304a4143401b833a006c094c7b50e4d006e0ce87270246008c00f82870d8604a406384cd010a52345ba8b771aba36846bb821d122a06340c79249157e263c00d813914fd0676011801f00b6031c8d58bfb1b2e06740b9816d001e1a5c2d1419d8046016c06391ab17f6365c0ce948d0f0906763da819d0d9107a606392cd2355067602d80c70246008c3e988ed003e1b0c8808519105a46ac5fa8d771d262fec6cb8541157e3eec866819d025204cc69786930d2a39ec05e90d4833b031c09187d311da44048d5819d17f504a629d926280b7007c3c0812900b605cc0b681d9001e1ed40b2419d9b2e01620b2d419273904a6011801f0d9204a405585e68253017c08181230fa623b400f888110ea04a428c8935186a392c6aa87a30f5e2f5c388870f141a39643468507156222941a0412980be040c091887511021f4c476801f045a226c44c87a30f5e04a48d58bd70e221c3c50693370d1904a65fa8bef1d2635543468a0d14261c742ab91048207048c3e988ed003e24dc88087a30f5e30d47258d5517ae1c443878e59141a1a543468551156204e46368ba7114a191a02dc12314ca007c3c080230f6a0aec29d8c7323a636cc0f4872f1b1e2edc7774059a512251a011c01f1c29008646784d8803f048c011801f0042015402c81030252059402d819d05020a1421f82e121290a1647881530eb62224043835d2a2a2adc55d8f411b02357473f8a31187e0c5c77a8ec9296a232c4108b61189a41d472d89850996087423689b285030594356419d82ca04a400f83030d8d016e010810302ca29540948059003e008c27a805b060610fc84d901680b7040c0b280210046579cb0d85ab00b5059609181290042015400f817f033a222425e8123033a22240b2802100aa007c0bf805902523b04043814129ce3194815835d119622fc47587cb0fa22aec8928e071cfe28c45c89608833b00840818165147a04a402c8055004613d46e6840f033a10fc80989f9131615ec86b8725201d067600f802100aa05fc04390d082cb008402a801f02fe048c02c8129060623bc3eb96051d82447c142816482530a0436382811d82008c010810300aa007c091817f0faa06740da8bf314620b9c09488df223d04a62bf8889084e04a4891847501ae35fa094c4b30252139a23ac4272abd0b9e091801f004201541408ec1033a06d45fa8d77111238da0cec103004238040108103149e008c27a82811d82007c3ea805502fe048c47691ab17de35540ce854b1fba28544ad9250833b00840818a4f004613d414084270b72149c299819d1fa90a16091887310fe008402a817f003e46ac5f78d5517ea35dc5fd8ae511da1f5402c93f10ada43cc62882e70292053c67081a5010208540e881d3050a45fa173c12300b2008402a817f003e46ac5fa8d7727e243cc6288c6b10fe15b45d3887317de35547498bfb16062b9447687d5020652ec2e186930c3a11d41758563130628343cc89da8503008c010810300b2015400f8123010e0a0452a82d100a63d8455d8f411aba39fc5188c3f05ce14bc444875b23063bd49c694e3111252d402a875b2ade2d845aa8c4d188634c2297c02300420a040818a5500b2135621384f52aaa404440a85b888eb53cc8c042e785021ab2168c2d91f890a06010805502fe008c2138103003e0a0402982e51ec2424484a42818042040c29c41298a5e26d2086cf8d1ed5040e0108103003e3b0409481030d8e008402a810d024622240818ec100b2233c00f8023036a2fd46bb892f11be23b42bf82d10f6a0084011828085a323a4471888900aa1d6c0da8bf51d5a1a245f98a3117f62c0c57287d50966139c7b79343136e33d428089490ca2192c24981d112f20a4410b821b002a4ac2140c43f15de37f420d81930709043608186c70042040c08682d0835b1a4c2e183a6821b040c08687b51d8200840118281024504360918059119e007c0818ec1004201540da8bf51aee23b4497887310fe2fbc6aa8bfb16062b943ea817f0a9604345098e5903a2272c4bf848d052a452411a82170292053c0d68ce0850310fc57785250a6237f47ea8fb90326106c4128823124504360918059119e007c0818ec1004201540da8bf51aee23b44978bef1aaa) (ReplayFast.packedGroup 6 0x20244e987ad0d5b1f3437045fb8246006c01186ad00da01e40a288f1003e17ec05d80bd1d2215343638c41186a2a446cb8e4b07ea168c348869313a61c5c42f92be8d8f006c0a2812311e2007c7518abf126a231ca91885310a20fd476186908d5b031c92646979d46173434845fb818e3924083806d155a2be469745b1803e1e0424d85b10f6a28dcaf3961b26ae4964372898922f23522150c01f0b3e36c45b88ecf1b020a822d8c49b1c460a6627282988937007c24d86c2894f031c3bc449b8036048c00f86bf1c2a129c103c1450fa623bc02a817f040e19241f0849b235601e44168bf51d261a541adc35b0d25129e00d855b003e38540a28123124e1afc3e988ef0bf6031c24d91ab17de1c542d880e3094d17ee00d855b0fa6048c477801f1b322f045fd8c890d2a1a4c8d58d4500c916c6091801f1c2a249c35f87d311de175c33792a91051129e3e991ab17ea19d47498f2488cf13d460843579c961a3a00dc01f00361afa1a0c8cf26a1070e592839e8037067409183570036070c02a834105ca014c0bf908708ce293c2d891a309ea11d621390110b71119e3da834086af006c0e1805506820b947b887b5149d0d0600f801b038601540bf8341010a434470a43418682070c213801b00aa05fc868806b28dd0d060e1801b06ae0d0429c435780aa05fc7b588090afe290c49087c506a50d061a088cf0246007c0e1842709ea2a9402a801b17ea35dc49a88df06ae15fc521938915de07e44c58dfe86af0d04467812317ea35dc49a8939109a070c02a801b17f615042f38bf11a9e3dfc9f884670fae01545fd85410bce2fc47bf88cf084e05fc697818b06ae01ac03680e708a630cc53982ef164a0e7c1e043578fae2fec2a085e717de35545818d2f031601b40738ce106ae37aa233c135068a2ca4673882f106627cc1e089cf073d0d0629a81c3803e070c3614281a59a06d20e1c01b0386031c1408053210e1ed48dd85b08503070c091801b004606d45fd8541050207a428386da8503070c00d80c700464344042806b083e14ec2d241e9818e46ea0e4c55d0fae3d520e1c01b003e008c0f481c300a6421c3da95e70f461ebc8598bd68387006c01181e90db60a0400d802302861f54091801f119e070c34b83410f42202449a8065288a30d20e1c2810036008c0f481430faa048c00f81c3157e1e840e48b7116ee2de47028e4b1b4235ac96c818b031a20240798ecf00ca01043478295051e06542a78f268393048c00d802305021e840f481c3157e233c0a185a30b3e15542a78b5708ce118c60d80e708ea07245dc447582460a0400d85a30b3e15542a78b5708c6119c01187d50f4207a40e18abf0286007c07980e703922ae457d8bf1031a2024767806500821a3c1478f27032907264678f7f1a9e0f040e489f28503006c01182810d920d260a187d50246007c1a48341126a146423a8c348683050c3ea8123003e0d045b88b7716f2392c6d08d771ad6062c0c692490f422024009806f1ade019467080bd0d1d0d0609188e3003e1f540a184a70692167ca6582850a9e396c3288b4b11ba251c924807b00de0d02253c555096a0c947aa8b710f421eb47028bd703b60a521a0d57b19c2310461a85411c96062c3d080bd06810d260a187d50246231c45d8349094e381c6738285174e2dc45bb8e4b1b423edc0c587a10329129e091801f21be21d461a910108eb392c3d080650d290d2609188bb118e050c3ea801f1ade19445d3828516e22ddc5bc8e4b1b4235ac0c587a1101206541a0c0650d1d0a16192859f2996379a140c01f0156129a0f4c1430246007c4768b37030645843c791bb00cb1c3c3748bd68037007c00d86be8043233c47680212431012e00f86be80370674025805502fe048c14e801b11be008c0328129919e24d428c8c410f9a150496c89150bce45ba032c04b050a048a02dd2a70da1012e00f86c30246016c00d88df0046007c2fd806500961c9c1a088cf08ea24d46208d970b46532c2cf84b50a062d9a02dc01f0d86006c46f81230046016c393828102523f8c6064129818e1334042948d16ea2ddc5bc8d5d1aee35ac10d8937157e20243d0871b2c3a3cba02dc02300b6031c8d58bfb1b2e3eec011805b018e46ac5fd8541122a007c866834903d2107c29d8c730a52388c6668fd51bfa1b440b6867c803706740918129053a1ed40948123004601540bf801b053a233c3248a43057e3f1434b8cdb10111a5e5fd8bf50a8235dc96b84ca8c9323b43e985188253006c094819d0bf7031c091802306c21c9c4678507157236847a08d4f16ee2fd461f87a110122afc49a89390f9a1eb44748bcb21b6339c41789f28a0f233c06392d9122a179c6e88ce114fe141c63587a1240a1f3428c957b1012238c6b78bf113ba20cc7bf8e2c8bcf01e4079818e8a0f338453f92050f9a1464abd88091ade2fc44178d4f13e50d8606391ab17f615046cb92d9122a3eec91390cc8253006c283806580ca04a2081d2d9031604fc7674065803e008c03286c302461ed408180f706c236847a08b77187e4fc402c436191da4b5c0c78947117e1362032c01f0d86008c3e9812311da007c07b806515722adc6d08f4115e2392c5bb8bf5187e168c2cf91ab27e215442ab87a30f5e2d5c5eb846508c61c3c13791a90a5d019607b81230046)) (q (ReplayFast.packedGroup 6 0x2401184d1113636740a28f99031a02f41a442118046048c00484d1028a23c410886908b5707e4726880882cb041c01185ab02ca1f4c0ba45ab883e007ca6f857d1512035c273940a82eb4b440044165883e163c8ef8107003e05d4368800f01ba0c340b29262820f008c0918009020e23c405dc44b10e221f425e80bb17f6310449a85ab0b93008c004867911362024673822d0f4258522d5c1230012008c47884bd0176310449a8bc1089621f44388145003e1a4c3e687c70b522f9c3d787ad0d9116a65c78e070c0222740228051031a38441fa44bd8012048c225887d10e2008c47884bd0b561f343e385a9188224d444d85b3845a587467345a98012048c225887d10e2008c0a288f1003e15045488f99031a39ec05e8ecf00860fd43cd88a9295a16a22d5c12311e207e45e08e4b0a8230d47cc80bd0f1e0a8222cc009003e497c2a98b711b02575c1fb889d14e102ee09188f100aa002400f8d9724be05142a08a911f3202ec0c6444b8046051409188f100aa002400f8b431d46310461a85411522365c7258f9924be004c05d84bd0d2a1e5405e8ecf00860fd43cd88a90b5245340ca40bb80260114767808f01762a6c1fa8b0f1c3d041e20f801f0156015406e926302da05cc00785d9061a00ec5ae92730379037620f8184806f007c3618037020e0024225863b0bd6008c00f94bd028616cc347805516f62f0201bc1230012008c2f5844b0c76041c4458061006e031c269808507c2172454684210046048c00485eb0c76222c030858f0b9203742d58d1f1f5a209c49440dd8b1e0024091840300ce21b41a58611095a12ac3968447057228d449680dd13be1952030c8f1028a1a5a01bc1230012008c083888b00aa133c247844b006e11642fd80610b5618444138cb08b5718ec2f580230012048c37187330e5a347c41288b3146a299c2d588da8bf710742e4c3a322551166201806710da0d2c308845d08b2079c39691d30572037413040378896048c0048023020e222c02a84cf091e00dc20d8415116e32c2247c54b1d66163a01bc01f0c6218cc033886d0696184422e849f1fe21b8c787803702264592083c01f0d86041c24785b3889618ec2f58023003e52f40a191d50369123e00f8633020e031c225863b0bd6008c09180090b6623c40a286911782392c2a08ae5152230d45f789151f3206347518f31002621c43e687c72776392405d83f5020a0c74247833316222c5c5a38ad70dea4dc425984d10866419a2d9c41f030a498c03080d9001e0c340b2d4d90701041e00f86c3089617ac31d84bd020e05922d5c12300121f4c476868d1782392c6cb8bef1712077a0b2c01f015618c40b24107889618ec2f580230012007ca5e81430d1e2f04725854117de3d640c6818b2a76004c60f920515422ab40478005020d12f609180550046002400f88f1028a1a445e08e4b0a822a446cb8c351f32063492f8ea3126a004c438887d096208b444e83f50086023c1998b0f153512c6004925f024622ec69f88211cb6126e26285a282cb015420f818524c6018406c800f061a05942a38b5c8897007c3178674881f3e8400443bba91a1082172c41f07463c6c17241758012007c20f83a302ea037c0b68d09297a4b4476e42e5883e354a150c123001224dc49a887110fa3d3a0fcc8f1028a1a520bbc17717d905d620f8175040506161858f7282ef13b450e41758616044a0abc13329cd04c60bb830302e9041e00981068097015451781228013007c00486be803705040c28abb1aba2adc6c08e05010a014c7018ef7271616a41fa8321210629c43878ff680130674004805502fe048c24d8a430036012c6e685ab11e20514098815701ee062c55b8abb1b02392c6ae87a305421f5417286950d261ebc0fc844b19c907e631d801b093600246e68145024623c415083170b56103c02a801f09ea44cc3b489b920261214176911903f212c418e83f5071e0e341a48db503a616ca1a4c07900da452a176c01f0c6a19d2150c009093616ac20795e7003e4d5c4dd89192265055e004804b0a6d04c600485390097048c00d800900aa05fc02587b50262055c478802282af233c49a851918821f2c3e885411a9a3bf2098c0090936006c00f8123057e1bbc22584f512321722025c7b50a6a002600f86c30036007c011815700121afc2ac87d5018e06d48688f5517f6081458187048013055c011801b001215646df8f588013007c00d81570ab2008c0a2812311e2126c02582a1146e103c364844d001204c498283bb1d2104c6364804b0faa006c09188f1126a146425e8c410a824b5a004c78109f23f440988d8f1fbe002452f42a18246006c0ab8559004623c40a28349260a36c4748801301760a820abc01b0046051402582ed0d8e031c0ab90d301ee15347cc8da116ee2fd43d785a310121e8c4e986ac82af126c2fd81568d8f126c2fd95e7146e012c176801b00461b1c07b8f991b422ddc2d184b317791b1e24d81568bf7012c17681230036008c0a288f10936007c4678935188215046cb8f990a0e06342d180f70f0201ac25985b18576500c9fe823885db16c424d85fb05da1ed451b95e72c364d5c92c86e5131235244f08f8703ea117a2fdc6c90b62006c01185fb099a4eda2fdc5b1018e006c01181450bf63e649748da10a9a2ddc5fa85a30f42) (ReplayFast.packedGroup 6 0x26403380571eb22ffc02a406782460024011801301c6047c04c888b012e049401e8067018e4f447d48085215e0f8424a88df11c623a4a7295cd0b1e03c47f1883518c2332414e40979f323d0c75140678012026402a84cf0246222c6678009013201542678013023e038c01180670d16181a033c023024623b446f800900aa004c04c888b099e123c0928173003e025c05d882b02260f347d680671ef2046600f873b0ce618e2089c41b1d060d1c7e640bb8012026405d873f194102ee09180230ca2026400981270012103caac40998026047c07180230176015402b80bb00aa004c08f812701c6008c0918009003e026447881451f3211647a08119187e1f343e387af1d4624d45f3887110fa16a205dc013024a00f408f812701c6008c00480bb0faa015c0a190871eb21cfc3a58ab71b4238145bb920b0f46448476982950b46153c51040bb8246004c08f8125007a038c0118009003e026447881451f32084455b8da11e8212f42258d811c962ddc5fa8c3f10e221f492f8935096217241168693113a1f3484283f48133049400f80990672107c0b98f1b083e31cc93e84128027008c09180090026237c05d805502fe065400f80230176015419b87d50226054c00988df02fe20245fa8e930d2a04643614337817610cc00980230246044c493805511be002400f819d069211640a28f41023230fc3e687c706b5044e05d805502fe004c46f80230246002408981959116124405d80550012134c091888b02fe004c46f8023033a02142af893718ca1f343e38c41187204e409f8ae51462086c10e89b509324e9a089c0bb2286004c0ce8023032a050c05d805502fe044c67c91ab17f6150419b806b09150cde05d906c832b02ec8a1857d29be108400f86b102da1b4419b416596f6310205dc19d0026237c09180090176222c05ec4cf199d02ee0098023024602f446f8009042202ea05ec1230026237c0118009003e044c67c87d302ea02f43ee855d02ca1cfc3a585ab178232247db839b1a8a226c6da4113883e007c187811307b61b4493540bd803e06543da876b0179065600f80ab0a7a14ac22f8e531bfa0cda05ec01f006f02ac00ece230a5213847874013803e1b0c01181230012007c00e94bd0286004c4458f0b00aa133c0b2873f0e9616ac6208c61226e437c49b89391d46180441c9249183e062c55d8da1076a2ddc2d9836706da0c9462880432691004e00f801d297a00dc0918009004606d45fa8e9317f6150406381650866050c02b8f071eb224540098e49017a1a4c47894df1512139c8334037804600740a1801f297a048c004805502ca1cfc01b85ab11e2112c5e08bfb18821a547db893510e221f42e441658246008c0a18009210e202460f8bfb17ea365c2d58e931aee077c36f8abf1752065480688e90776059201bc01f0156015400e94bd006e008c09180090e761cfc2d58c890bf6269431c85d701ba0244476855d142917ee00e801f00aa002439f85ab18821d2c09180ab004624dc71b89390c020374415809181222fb22d5c023028600242a08d970316307c0ef9204877721f441041dfa416126c0834165824600240ef882117ea231c71c41078c46396a00ec02302460024083888b003a23c40a28ea318ca31040428164803b048c08380091116008c00e80c709a60f842c780f117f631046308f31126e437c49c89b70f9a1f1c47186f3106a3b52078c0850012134c091888b0a822c8c6cb818d06d604cc18e83bb083500760048055099e03c47bc80f1003a002402a84cf0246222c011873f0e9616ac6208c61226e24dc86f89390c0220e441a89af17362dd41da85b306ce314424b8051269103c60048055099e048c4458ccf0012015426781231116008c47188e901e216ac6208c61127226dc41a89f1045903c6011812311d21f1c3e687d300120154267888b0e962f9c5a38651189a16ac6208c61127220d42d989af076a26145ba84931a7500760048055099e048c4458023003e03c449b9101188230d439f874b1646392c34a868d073604fc3c786e114fe01ec7d3801d06d903c60048055099e3de401181230012015444584cf0e7e1d2c2fd8139027e103c0b28c411272180492488390d9255646e8807b01e248b40c746018246008c47488e31ade08b43d08bca8bf700243a5873f0046048c47688e911c60154267888b0b562f046208c610d1e1e3c5f38b471b6a194462680bd03162aec1da89390b6720e441a89af130a125c1b345ab801205965bd8054820f008c0918009003e041c0b288f1028a0844219820708b204643e687c706923d0461f835b9d4624d4438887d0b522f9c3d787ad147a16121a4c02308b20d2408cc145024623c406380090232202428c8d2f10fa2fec5fa80790a823a4c1ad8f9888b3008c0a2812311e2031c00485ab0f9a1f1c22c8ab71e82392c61f86911d4624d444d887110fa16ca22cc0230246031c2d583498422051400f89151f3239ec01187cd277614d2108c023028a048c47880c70012007c2688f6304220d243e687c70bf631046308ea3126a21c443e84590b5231445f386f319d917ee96780088693008c0a2812311e2031c004801f0232202428c8d2f10e221f45fd8bf500f201b42a08d971d263e642588693017a531a108c00909a2008c09188f1018e16ac3e3821120e2))) (q (q (ReplayFast.packedGroup 6 0x1cac05d420780121b9c10340e78246002400981190252026446f82bf04221e1c395872901cd08463808e2b0ca908362c780230096048c0048827122e049445988b70e523ac43c3899d0dce37f420a8427125a081e96887cd0f8e1e0a04cc1230026026400441f38246004c011804b018e002400f806b0da202d40f988f1028a3c1c0c68c650f9a1f1c55d8f4110e221f46ae8c3f2a8a43c415086f500c208540fac04f14e107ce00f86d104ae01ac02581230026008c06380090232163c0b681f3119e0a7426892f70436073415c87c525a107ce00f86d102da048c0048013009604642c78257016a01ac06381f30f8a54a4abd8f070a3203cc438887d027e238c74f41f38246031c00482b505720afc0e684d104362b846ae8da11aee2fcc0c689350d163cc2093c8b70839003602581230026008c00f800d0baa17642eb812711e207cc103935702521b94106882913261ce40fa8d10841b048c4138539089a42e4106833d1a21083652f834d09561ce2094c1230026031c094420786c2081a0f9c01f0c5d0656a6183f4824f007c00685d70bb2175409180130046012c08c858f19f2049c33786e503e6003c0b68257032a1b04437882883e70ce40b981f2832b05b412b83af01c102662688098824f007c317800d803e18e42f58023009600349e58061828a048c478801300120184348887110fa2f047258541186a179c96c891521e23a7a006c1230026008c02586750232163c00687fb0e6a1ccc09280bb8caa32c405d4125922e22cc51a400d824a049c0ca88650c22003432a41958b1e347a093c33906761842092c827122e22dc308833902e63eb208cc0c706c2587c32440e78ff6163c0048123088e28d4496861313cd02ee12b82b881333674283404b803e012c361406784fa08ca025c0670246004c0048023009603dc04c8f991b423d045fa8c3f10121f34ab0404b80ce048c01188f100960154009844d01ce049c05d40e78246004c02a84b309c2168c6888b771aee454a05dc01f01560aec651925900ce015400481231e1e383c1c2823b0a2e14b452f81c1125a4d5c6a440998246015400480991f32025c6d089ab1dcd02660a2812311e2004c02a8009003e03cc073809913563cdc2d18ecf16e22ddc0218d811aee38bc1fa40998026039c07980090e961cfc0a2812311e2015400f8b431d463b3c6208c35008a365c72591d10d2a1f1c5e5404b80ce015400f804b0ef23852025c01f1c2a019c02a855b0012012c4d589a50b4239944864067833a004c0918055003e02ac00480230232019c0718099032a049425c84c5041a20243d187cd0f5e44845f38e5b017621c443e8e070ca222fc1c98a25126902ee3e6812301762ddc6d08d771b26062a106c125001226ac1064125803e02ac0ce811900ce026407180230026049402a420d803e02ac0ce811900ce02640ca80e30046015440380090e961cfc09180132ab21e8c5e580bb16ee35dc49b956f1add02ee0918009003e168c2cf84b9098a2d9c28285030176194449b8fa71e8e30dc09c813f15e2083205dc01302460024ab788cb144902662c7801f1a9607940b9934e80cf067401180130246002400f8067013221c443e80bb01ee065440487a30f9a1ebc5f386511c0e22fc49a8c3718823dfc2a083c9031e005c08141958026067407b811900460154004801f17e22fec57885411b2e063c08185a30b3e005425c84c5032a2d9a05dc19d023202ea093c01f0ed50466009812300aa002401182110232049c1f04119824623b43e9801f01560154004873f0e9608b4438887d1356269408c85a30bd62dc47258d550d1a0e9c506422d80121cfc39d812300aa38dc6208d971712168c89084b305762112108c0230026048c02a800900ce0264093c87110fa19248d588bf17f620846cb8b88823f154472d40998012019c011801300aa007c39d89ab023e026407b8125a53a168c5b98b771efe368496c8103002a005c1df83c9113a14ba08fc067001226ac39f812310fa21c4011801300aa1f4c476811f01ee4a742d184d916f222fc6b58e072ab1047e09188ed0e76004c00f80ab0576328c0928c7322a614b4078939e80cf008c091801300aa002400f8067126e30dc6208af10a82365c96c812707c244043e287cd0f8e047c07b85a30b3e062c0c784b9098a2d9c09f8505041b48c413741278046004c09180550012019c49b8c410a824b646cb8c3715e21cec093809901ee168c2cf818b031e12e42628b67027e08340cac50504dd049e004873f0246004c02a8067126e30fc6b58c411b2e150461b8f7f0046007c3e9812501ee167caac818f0aa22c9c67b8102824b31046cb800900aa55b439f873b003e02ac15d8ca318e603c42d1859f273e13142a892b70a59019e01181230026002447680670f8a1f343e3868b023e03dc0c58f41187e55bc3d7865117cd047e2c7801f015603c43b581138576328c68d40f19ca60964114949680cf019c011812311da238c009801f10122fc45fd854125b202ec07b818f0206005400b852e8177007c3b5809880cf00243a5873f0e76008c09188ed11d2238c009801f013203dc033956f119630dc62094e51efe150408180170791026600f80ab0576328c04c816d02e611ca04cc2bb23a64bcc9ab40679c0e555a009c0090046004c071811f024e) (ReplayFast.packedGroup 6 0x1d6c2df8cf51df23c0a017c009024600bc68586d5024a29741669144824b0024091802f1a161b540589047083e049452b894119360c3c2a38eae824b0024091802f1a161b540588175083e25a40948c9b024a2502094c30f109104960048123005e342c36a812518e6107c49d812923be10120bac5e3001104a60048123005e342c36a80b112d201ac20f893b24c604cc933816d225e0c3404f88491c460f6c3ad83a50dca20a419f85eb001204a40c38ab71576392c73f8f1f0d2104a600481270c4e2e5472586610d21049e3338008824b02c40178c731a1601ac20f88df24c6477c4a0813324ce05b48978405148a295c186809f11e623e43ad84d112d2388c1ed8849090a0e943728829067e17ac09288831042049c0ab859d16ee04a495d41578aa2281c5018e5b129226c45188c7713e504a60048b751cfe37c2093c0090252061c55b8abb1b42392c73f8b770c4e167432d81268253002433186690c4e2e7c5ca8d971c961674093ca0b0d1d04963158b9f1d5a365c62e859d140e26d2017c41f0616037c1d183a51f2611f42388829109243ac0178ca48247002406e8d0b0daa037420f8119128203dc52e4119883e326c187926b07b503de639841f24c6477c2029267061a388c1c3849f070103ce7ae826e81cf194461540d989b222b205dd5c9173502664b8955c80bb3dfc78240419c0e3c445f381d30fc62e645728722804727cc4a48306803f26bc4ff89f28027090411f9302801b25dc4da4009803e1afc00480230faa0104073819c8013048c009800d0012222c02080c709a601743da80991d820f8405d829d11e2157c49b87cd0f8e310461c8b23146226dc4da87af17961594629881b05ea355c4c240bb81323b0402e800d0012010426980c70246004c44581750f8e52345ba8b77146235dc4da93f5126e52d43d794ae8133048c009800d0082002402e87b509a603dc0428fa9253a143c14e405d801a002402084d3018e048c445802300ba23c42af89370f9a1f1c61c8a31136e1bcc08c819c80bb007c36180230082048c009800d0012222c0428099053a017446781568133039c3e387cd001a002426980c70246004c7b292db18c23324379878280bb0034004804109a6031c091801311160a742be82bf119e2e34abd8c410f8a2b946dc82b6808300240068055099e048c009888b003e008c2d18b771b4235dc9fa90df296a345c410400d803e1b0c006801302460024020814100461f5447880e700aa156405d90d3025254ec404874b0f061e4c3c793f900a73a543494041801a010401187d501cd012e26885a325a22ddc3e887cb1b421ebc85b8be68083004c006800900aa008c0a1804100a63d6486990871b4215542a7873f0e962ddc3d185a31796473a020c00d0026015401180bb0096050c3ea8009003e04a4a9d88090e761d2c3c187930f1e065404c805d024e237c48b8fb70caa2f0405a85411606062c0c6828f01e60104767405d803e02ac006800901b232c40bd820d00ba049468884e1132e44d2092c82710021b940928fb309c22672093c0990e76007c055800d024e2004396866f0c71049e33781ed003e02ac0f9882512c6195431c8d0904061ccc093836f146a28cc4fa884883e707b400f80ab03e607b400f80ab040e18e2106c53f1a11081e00f80ab0c161ccc0de803b024a0c4468441ed8012007c37285d503821c244b089651a12049c6fe833b133a04944144127824e347a0cac1430faa048c0098009003e038c6a5818b007a2adc7a08e4b187e3edc347956f11c623a45384099803e02ac1038cf903da06540098675003e17641038cf90132277c45c83ff080e42e2103c01f0bae19d20f6c1ed032b065437241ed8cea007c2ec80ab0c5e02644ef88b9075e003c19c81ed00d107ce41486090c71065600f8ace825300340a187d500aa048c0098009003e2fec5fa854116063a4c6bb92d903160634ab780f31d9e0114020911d0d2a1a3c147854f1ade40ec70d825281771f540098123001204a4a9d8809240a1e843a581df17ce2ddc6bb80ba8253004c091800917f62fd46cb8d771eea02eeab7865122a5012e0a187d50246004c004810d0fba1574476804b0e7e1d2c46787830f261e4411892b31425012e0918013001204342ae873f0e96167c5bb87a31aee2f2c9f8956f26ea339a006c01f0d86003402580bb0046039c3e687c70f5e046205dc013001a048c02580090046039c3e687c70f6a0a74268929d0b4601e40368b771b421ebc96c8cdc8133007c33a85d70c5e20a419d93be80c30984360400d8246004c0258009003e00340718d4b007a026401180e711e205147cc80970f9a1f1c55b8f4110e221f46c08c3f21e2339c5388b61174e018458886471b9e06546d14099801a352c071804b00260024091833902e6008c0738ce90f8a163c05d81f11a2204a404c88df084e3f6a05dc2b904e20ada006c1230096002401181f3001a039c3e287cd0f8e02ec3e988f102520bb408c86e70f0e1cac39482070caa32c412b92390571081e45788b3247228d208cc123002600245f395451e86390a05dc04b0046039c3e281f3001a02ec17640e78246004c06380091e622fec5fa85411aee179c96c89152ade33846b7851927a6440205dc1230012004c02580230232163c0f9800d041a039c14e82070f0e)) (q (ReplayFast.packedGroup 6 0xbc07d802d00aa05b4468829d03721ed4ab2802a837300240b688d100aa03ecab281b882db0024213816d14a6195c16690131bfa1b54131416d80121ec40048a5d0f7a0b4207bc58f0fea33e40f940478012134407b402d805a10ac0b68207005e011c189831105da07dc116833d8a7e31ca116c2bb1a2214b40f38d7483ef002421588d101f604cc0fb822c866f14fc8e94313808e00b4215816d005e0954188c00911a203ec7958c3718823dfc2a08d970316167c2d183c50bee140c2438c66808f00243d88046857f0aec15a92070df1011e016842b02da081c02382b98f7a0022116d2670806471a0f6d4472b05029600488d101f602920b6c02f005a10ac070c1851e8230fc0f6402d805a08b40708c7305da14fa070c009005e03840b6820711a203ec15c88df126a30dc6208f7f0a8240c4035838705de0f2215cc02d01c205b4103822d05720afc176c7b300110afe29f8d110a5a3f546fe809f1e510ae6004802f11a203eca2387b304e30e1412ecdfd1a2108b6070816d005a09c412a822d04b90a861e4827d9bfa50ba116c009005e08b436b892084e303840b68207005a00bc2c78c73045a09863bf8a4d12b6361212ec009005e234407d82551e56222461b8f7f04ba1a8c6758e8284bb34441e28dfd0712105212ac009058e1dfc52693e8845b002446880fb1e56222462080a5814a0712103c009005e13e479592c1188105b6004802d05360384017820702da51a4108c009211631cc84b86d502f23a0c20d8dfd0b8e117a0b6d08b053631cc52882c71282326c973816d045a08442a1422d869e3442103c0e1005a00bc27c82070eaa08b448889130fa65884404422d801200bc01680e1040e394c14d8c730daa05e4a9c42078012394c259829b18e603ec52882c7040e326c2d18b771b42062c09982118a2e14544fd82b512c2411a103ca51128107de1778c1a83e71d9471441f18012163c27781f70dae3462070c02f030a3d0461f80e103db36845bb8ab91efe021c062419da52e3eea062c00911a203ec15280c50b450386004819d005a00bc0c28da117ea2ddc0708c9b122607b42688a4b22361b543b241ed81ee00220cec009096600bc07bc0fb2601038600489411fe6294451c875b10123eec3d59296805b00b407040df8012233c07d818515723dfc1e28cf1010e4c041528ba1090e140c22b822d164a20748d785f5073d00b6004802f119e03ec01688df126a30dc6208f7f0a82365c1e482ef09d2037a016c009005e065446780fb005a03dc0ce838705de0f247bf8b7303da495474141ed80120bbc0998c1c833b01ac69c816d0421065600488cf01f6021c0c29301054a2ae47a08f7f187e031207bc009005e03ec25982072602160c27c8e831e5604cc7a2402d801200bc46780fb07120f145998f7f1e822dcc61b81851e5613e484580f7005a37f419d8373032a117c18881ed080100b61c2802d1e5227f463940f7801213e406fc0df070d0386004802f119e03ec07b819d1bfa0ce40f882ef06e20f245998f41030a07cc64d891319aa104418992e701c2117a0f9c47918e6470c74141f1801200bc07d80f7033a0ce46fe81f11222326c4898cd5082220ac0f9838700d6095422f846104ba34e405a8009193620ac48988cf01f63bac81882a5090e2ae42cb864b1efe33c45938b09078a0f241cf83070c7e1704336425d801201ac07d822d0b2e0a9212ac0090a0208b469c80e184ba194c070422d801201ac46780fb015a061498082a500222ae45d084871efe375498d83c883e700bc00480fb09664c0427c82070a02233c2d18eeb16e62ddc03e8f7f1a9e36841e283c925b2334c5858b29060e0e7c4a4937683e3002401780fb01ee25040f8845b040e0e1c03581f3042334d474141f3801201ac0bc816d0daa07ca103c4b32602394a0f8c009005e03ec63992871d0604cc0bc86d503e20e1c03581f39a7235e477541f18966181a0cec19d03e2326c18a831324ce49b20f8c4151dfe31cc1889266833b0dfc1c084b300d63baa07bc009005e233c07d8389078a2ccc7bf8f4116e603dc6fe8339067606140ca8e5308be06741c38313062220a40f6c3af001d067606f8008832b0eb41d5882909d24b9a0c2c009010e40c207bc009005e233c07d8389078a2ccc7a08f7f16e613a41c280df80d640c2034c41f06160c340348c7324ce49ba017c02f01be0a7420f853d0a56117c6fe80690a7a117c7f780f680d337f4639841f061e0c349339263082633e43ff83a3074a01a449140f780120dfc36484b31509037e06f857d01ee107c7208dfd09b619f207bc41f24ce0c3429183db09ce101c1bf40df801200bc46680f711be24d462085411b2e037c639841f09d20614004841f010e063c0c680f90266095471140df883e037c20489fc80d3003c43281f11f7e0dec0344185943a422c0b683a308260f6c6fe833b219e145422f40f7883e03dc0ca830b01be061427783a3074a3e5c1bf847d10520ce463f8128832b107c639926323be499c202830d07b6388c20384e306fd03de004802f119a107c07b80df030a0e8c6de8d3881ef002401788cd24c603dc099806b07a900be004802f0a7a342c36a802f083e14f4639852b08be37f47e983a314a225046e18119081a128405886c9208e4db2092c0090c7e272c5e841238012) (q (ReplayFast.packedGroup 6 0x20242ad8d031f32062c6738be907d60fbc43b85f312ee2f3a247c00900fa01c407d83ff18c2414c6698a7f23a22d2c3708b73098a1c647bf89b108d60f22245c00901f6063c7758ab9098a3dfc5a5864b17962c2438b862b0c4e220c2e086652bf511ce14c8d1088b3002422c847309f20aec016802b0b3e2ddc5bc8da11ad64ec424382a525d23e64035807d026604dca018a7f243a52ac3cf87b10f561b8429f873d1fda4962243ca7d001111ce0048459057600b4015875507fe167c10f8bfb16ee01f43d888091b421e7c3d5880301f64ba47cc813306862f9c3e7853f1fe91166016802b010e087a225c009096e12cc06389d3080e231446b91f510423434807884b1b1220a43fd88d8880f00243258b0907920f141c784070c5a146c2df8306880f00244198d2b269617044288626843f002453e82a4805b00ac016821f080e112c223c55b228e00242a6855301f23d847a08c3f088d10460a28410888f002404393011cce130c4e984090c962324223444b880e00b409e802a888f317c8798fa6827b002407c813c8823002455b8e4b157233c4410863f2b3219b4348871707c504f600492e9080a0a942cf8137027a232445e807d19a62ddc53f8c5f229255e2203c21f0056101c2ad83bc881f15342a98009119a0f845bb85a317422d5c204c4090df90f861f08008881300246ef8f41187e24e473390f2880f002401684070a7e1b2436b82a71f11101e004802d00562334202c0090b3e2ddc1f0cda11aee340c49c8e6722910f5636b8008843f00b401583d507c2154c2a68405001203e4444821f188224e449b88c918be396c23084c5054e3baa202c00900560f842ad802d111210141d68087038a1b22202c009005a2334004802d0056222449c8c410a8230dc7bf83e10aa6156c1ea8dbd041e03ec1e293eb07ca062403e82a708c24c4a1ffc0091b2e150468191d087c300b401583e107cf002407c8889043e0a949748c4100fa24e449b88c922790f861ea802d111200ac1f083e71a2213840f381f687cf0024887835a87c300244668939186e31047bf8d971a6e00242cd84b303ee506407d844d07920bbc1c389f71a710f5600486d700590f3600480f9012d0eae12c8e52841f09ac711417da672098a016c90702fa00b401583ab041e152c2ad83cd09660dc427c43cd8eca1fd45288ac7223627e42e24371801203e4980420f80560eac1b8820e877700247cc8da116ee4ffc0438abb1cfe2adc6c08ab919e223fc7ab837b0c1a2d2c3a291af0c7a2f2a107c00900560eac07c8f991b422ddc55d8e7f156e360455c8af1028a05f401684370a7a3fcc46f83f707f20e2418e83db0a560c342cc9597199a117c1c28fef0162411c10782c7075f1dfc6e9420f80120fdc07c80ad098600f4107826f0f261622107c3f9034a083c74e833e875705f40168a511a22138c1a4880b1d5d0dee004814511fe3d5c1fb83f9168a192c1c78b111d3a381c19985bf1d4d0d261608a511032479c563417d920e00240168a5100560d2407d817d1f3236845bb8f9b0fea0dc42a9854d06f60b1caa7437b89a20dea1b8c14521a505f6004834901f600ac0a2802d14a20b041d587f510321cec1d68087030a134467f8ab9156e2aec2a585530a9a3dfc7258d5d1cfe086c10e81cd05660adc12b817d007a0ebc56881e30bda1c6c1b886270d1e17043208a7e875f2d140d58469152a001a1d6c26b1a210eae004802d069203ec0158a510ab60d6c68884e103ce32341cdc2c123b50d6e0438e8686930024016802b0a7a1b2407c8f991b422ddc99187f524b214ac22f835b090a16642a6834906f7002455d8d5d028a021c3ad91832c1a086c72d83710f4e1b821b8c0090eb62aec73f8ef5156e392c9c6871b11065664410435b89a20d260f382c7298100b6015802d0706241a016c02d069229141ad436f80d6560a1b0c009028a233c07d857315722adc55d8f7f1a9e392c73f83c507ce0f7c1b0836f0dbe1d0c2f68ef50c4e1704338436f8012233c07d8f7f079205140dc87a50f6e0c043f382aa86c300242f88a8f1c061a4438d87950f6e1f9a113c7f5058e394c12c82b3044e52ca1adc047191a52ca006c8cf0b362dcc5ba8f7f1a9e06e451886df0e8619c443b800c869b002446780fb0ae62ae455d8da11efe353c73f8b772072230c1e4859b24be2e8472d8dd518de2c14afb83071042170443b85ef0c510d26016802b045b241c004855b01f6051447f9339005e01c403e81b916722dcc1fb859b24be2e8498941b98012233c7bf83c5071a1e94a12402f8ab615cc1168da116ee497a016c0090f7a00b40dc8349005e4dca1a4d419037234cc0fb402f805a06e4017802b0a9610dc7118485094a3fbc116434796722cf46a78c8504c50cfe1fb83f925f253d2197c0090b7e16f476a43138b36522c8c7422d8012051447f93390ae62ae455b8abb1b42353c6c08e4b1aaa39fc5bb83f90b362e841168263062617bc683865b0d210c4e00483331502415a131c0090f6e4cac50789a313e508b647f93390be20cbc34880090f6e196476b88830c51081e330800883ef1fcc163925b1a72560a0dcc2c70a52394c71181e7191a3c3c40680b1208d00be00480f9005a00ac16385291ca6241c0a28e2304d6079c9908c8d1cd608e2016c02b09a2021c18c402b8012) (ReplayFast.packedGroup 6 0x38c013802f148a241c033806b010e01c403e80bf021e00342a580cb844e560a006c00d0966560a05fc2c1017e079498c40678056038c033854b06c2043c2e580bf8582089c05f40678056038c1ad834d021e0254019c1e5006500be01382c10056038c2ad835b005e01ac03382a7191a328a033c02f004e00ac07180090ab623fc0a2933900fa01c43d287b70dc22f8453f806700121edc3d288d3118227bc78891c5141e4cdc34840678012156c47f933900ce166c92f8ba1068e396c1cb83f680cf00245b98b7119e2392c33686170d2100ce1608c8d00cd00be013822d0056038c2ad835b0582048408781e5005e1fcc0fb85dd23b2394a017c02b01c600ba013c2c1005610ac01389110b1e29143fa91df1466043c023826b044e034440c92671dc61d9c01994951339009e0948047019631cc276890706de032c63984610a9604a40ab8009004e1d0c4b985ed0fbe28546418c851cfe3a4c7f0402780121edc3d288cf008e00ac07186e117962a045668ae7036e05f42cd84b92656396c0ee81890b4e04fc1278a7f1a0a0cc401382ab07262f4c5534027919e220c4a28301004e2d92155cce71e22471443b8a0f182a32120eecab9156e353c6aa826282fb00243d287b70dc2233c5b98b771efe33c46d083c90312169c09f8cb714fe19b4180863f09b1055e47988f90252011c0658c73037e13b4230854b058200ac071817d0e8625cc2f687df02ae12e4128813f027207746738b4b110625144e7931683bb00242f68ad719c207742e08bc884a300240c48ab71576392c73f8f1f0d1d055e004802b058204a402380cb0a9631cc23084ed037e05f43db87a511e623e446780e30b36055c5b988210f823dfc6788b0d079219b42e0830682fb00243db87a511e623e446780e3065e2f2c673894502ae12e499589f318f631e42a08bb103121a0c33641578012251444187b70f4a233c07183130b361cec5b98b7116ee3b1c76c88411b4202d40e68301242a0622065c129008e05f4035958302fa04a402384b31ca613b4280851302ae00240948047180610ac3d287b701961d0c4b985ed0fbe094434a868d192e18fc94187c084a32eec7498a31190a3f1a065c0090f6e1e9403e8071119e00ac07195e10dc22a045738a7f04a204e417e859b0aae0cc479c8e5b019616fc44191af05fe2ecc5e340cb80121edc3d288cf0a0e27cc63d8c7901963a4c155450780121edc3d289cb1402281411a91c50d2621dc5df886085fb00245b98b7119e22a5c72591af05570e548e2869082af0024094804709da300c47988f9096601f403888cf0056038c00f87430bda0aac2ab8157104216fc4418cf51df21892155c0090e861edc3d28129008e13b460184b3119e00ac071859b06262dcc441862119e21f04336401f80121edc3d288f311f257841978bcb0cda339c5d78bb1110625145188c79003d05f60948047085600ac17e817d02f2244c068417d885604a402382fd0a1e233c160802b01c6422c2918ab9156e36847bf8d4f1aaa2ddc1e4817d026604fc09c850682fb233c0be82ab0a5f17b43ef8e0282fb00242cd8ba1097205f2155c0090f6e1e942a885570555148e21582fd0252011c845850f058200ac07181890b4e04cc09f850781a2326c41592e7019e0ad477787c5208e07343738009119e011c01580e30f4a141a287c2c10056237c0688c8d006112f647c88f3189e0cba068d1df05823a0c0688c8d16bd0bf60048129008e13b46018e530a0212cc467842b0056038c3d287b70a2612f42878ab9156e2aec6d08f7f1a9e35545188b770792166c2ab85230dc20aac72d813f02720bf453f45238e8625cc3ef8fc68557002446786e11e72396c4f982ff140a0aaa287c009008e394c27685130f6e1e946018259119e10ac160802b01c606242d38133027e325c8e98eef19361f140e6882b0a0f2eac78891c5175a1f0426ccbcd1dad12f646f88f911e6325c0c48ab91b42353c5bb859b0aae280c4f98945255d04a60158121021e499c09484778a7631ca094c3390856477c2098c9b24ee02c40ba8477025100ae004802d208200aa1a9ca5b1d5d00ae004802d059a0154043802b06a603e425e8f611e8230fc26c888914b60ab4468893511de160472244d980120b340e2867f14aa0ab225ec009005a0b342208a5d0f7a195a1a9c009005a0b3402a80870056102425e8a5b055a234481886d71e821fcc61f893511be23bc2c08352897b0024016840900aa021c44481c50a6910262208a5d0b0900b6004802d0f66102222cc087018e0872204c009005600b422c83e116ee12f4207859f0b46156c2a686c91a22234414c91c908110f860048da11aee0f846818e67119244948a48936881f0024466840f080912f600488890eaa0ffc5178b9f17f631043cf87ab10123a8c49c8be90cca1c5c6594459801200b43d984588963031c10e821b094a40f40f1804f0c4d129610e821b207a1c7c31344998c4e40f410a448f89c6344222cc009005611642ad802d09161534247849108960a643d88d108897002451f8087030a4c0455c8abb0f62130c7bf8e7f089512466e28008891f3984004448b801215342a9875507fe2e7c5fd88090f3e1eac40180fb0916123c46288d70cbe124455c8da116ee474470d8cd304a204dc537449180122fec3d5879f0eaa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43343608b771aee4dd4361c60512691b0693885e08d6313446ce46ad80b617842ae8cef0d5a1ac40c586bf82861aca358c2d30efa157455b8da11c0a2ddc2d084b3047207347a586b28d5b15742688d371e122ddc03c8da11aee062c9ba83450d47181449c893510fa52da302c25f045a339a2f0c05b0a710fd644293ae835f0e341e241ab862e2a0410e821b039e07441998e5b07ea06bc0d5838d1785010604290d11116134c9e88fa929ca11e40e781d311ce23841b0850f04be29c4020454394aa0b4202dc2ed00b511e60c794e51f4e2aec7a0825f045a0ed461f8fc921fd016e02d80f908f2382444580970d6506a60d48753043911e6704854308f2016c35985e109061df450d45e191163d646d08f4116ee30fc69d849b241619e449b854f0ca2192a2a1c05b01f2015470484d3010a222c14e818f15763d046ae83b5187e2e641b686b307a6157c5e58537044e0bd46b7893288f30bb4704805b01f2222c23c84cf0d6644dc4768c412aee3e9c2a08d970aa2155c03d806f0316126c97f448381f24b12052c157014a310223cc88b00aa0214201c1c50a6d016e02d83cd85da38221bbc82f12a90dd63fa816f8ec6206202dc2ed00b50346438887d19cd01a620f8d5100d20e02030cb8923c9016e068805b0d6603e41e681451f3207fc438887d1b4208b47038b7724be126c325854d25d1016e0b78061083e0dd46a8806900b60e021bac53d18e5018635980d101f2089c03088df126a30dc6208f7f0a82365c1e4818f03164b642d18017027e1344767406181f203441bb816f0d6603642c78a3b0fea089c5198ea913c2277c1ba806109050dde035926501550dd64f0854308f211c465a406181f20ddc2018dfd06760dd422f899d10521184abf86c100c220ac268823d016a4a742d1806d00f22dcc6708b0b20a1120e8588dfd0676117c4ce88290e6e3e1c16384d1253a01ac76840d9844e197447680d882df034407c930502dd07d649b893904be317a0b7c0d10d663d646d08f4116ee30fc241816f077207d446f8cf9126e24d44158871045a15de7038f7483eb107c29e852b09d2168c22f84d11bfa02ac2f0841482df3d647a08c3f156e35547258e050aba05bc4768f4b22c24dd412f822d0f3a07d2241c2272ade18147ba43b98a7a3422068c0f914aa0344166829d055a089c35981ff91e20ee47cc40d181a2109c29b82272026149c29985771bfa136c0ff88df126a0e14620806b0a8217620ffd0b1104a0eda06fc8a9073d034607c90211e8230fc29b82271b8224d2067c2b901bd019e52b82c709f21dfc7b38a1d1b1e00c40678067095231cc7cb84831c6a2492033c2c701a236a44c68066830307fc0c040df801a295c01580e3120e0e0c2158697119e0aa40c29301157212cc7bf83c905de0dfc1c3833901bd0aa616082a88d2f10ac090810f24ce0ce49e28c9b061e0dfc2778e5d1999002660e80088cff3bcc004426584ca002233ecba1001119e67ca80088ceb377c00446739b060022338d4a7001119be61080088cdb2db4004466b9c7a0022334cd030011199e3ab80088ccb3c34004466390820022330d0a5001116de2db80088b9f173c0044225844a002232fd3e9001119766fd80088a37146c00441c5838a002232dcf3b0011196665b800883fb07f40044655932a0022329ce67001100a601480088c8f58bc0044643abc20022320cf35001118feaa98008825f04bc004463da4a6002231dcfaf001118d655480088c67393c0044631a35e0022317cad300111886acc80088c2f41f40044613a60e0022308d4670011183675280088c173af40044609a8f60022300d473001117ee88780088be74e5400445eba49e00222f3d0410011179679580088bc73a3c00445d9a06200222ebd0030011175676680088303060400445c98bca00222e3c6d30011171636a80088b8329b400445bf9dae00222deca6b001116ce78e80088b57197400440f981f2002207dc0fb001116a633280088b2f196400445658cd600222afc7b90011151e3db80088a4716f4004450f8f560022283c65f0011136631e800887a71e9c004436f8f4a00221b0c79f001103be077800881db03b4004434d8c8600221a3c641001103a60748008866316fc00443138c7e002207fc0ff001103f607e800881eb03d400442fd8b820022080c10100110aae3d8800884d7235c004425f91920022127c8c5001108b645e8008844f234400441dd8cda00220dbcd050011055e657800882572334004400d801200ac071800d2aa604bc21b815714a20a6c483812b0fea49640db934d0b960b1c15a82b7261e079c12f41b794a2375a095c00900560034097843702ae0a6c095854b0ab60f4c295845f1bfa3f4a095c02b120e038c99e800900560034097843702ae0a6c639852b0256117c04384e101a104ae004802b001a04bc21b8157053631cc48381b7025616720dbc437053631cc25984d1283603461638dfd03ce034477180b1208e0ada095c0090f721e9c097843701c62dc45bb8da1030e04cc09f81391cea237c05f86e114fe004409583a31d71055e00487bd001904a65228dd681a310dc1c240bf9aaa52846274067886e498c74184ed07462872006c02b001a294403380e30b95019e160802f10321d9c088402f8fde0442013c0090c7a1f6477b400d8056) (ReplayFast.packedGroup 6 0x214a72416f8fea29240b747298bc2000c095920880df01bc66f47238dd61bf65ea86f18e1a1c3c0fc4023868a2c2c594839f103a272c01143c381f62cb40c485a7027e4a920e1c0dd0de2233c7bf80dd0792178c32d883f20a905de3478a0b0d2103764678f7f19e2178c1e281dd08ae17d418981c2819b050c3f2855d1c0a392c7a582930d1e074426c83471af900de3be80368123268448883c301223a0c1d1817681232684488817b0746033406e83db061e02422fec2ab1c1117860478e088bbb14ec684456f9d7e388a172c17b1c4637f417243c3867247cc25d85fc821302840ec92670211023e155800280b710dc6c48909061e4b8a001c05b0d9203ec2f0808f0006382435a8f991b422ddc5fa83c287df2c046d3427b8576177415b94a5243d026628791f8811f016c3648099011e000c2f0805b01f60fbc2b7858f0dfa16847848b771b42062c35a83610266324404292d7066e1b1c3e286e704f63d522b7c00307de03ec04c85e10d6a050c37e890b03150fbe04c808f0bc20fbc3e9856f099e34ec7aa8b770e7e1d2c1b08da125ae1b822b7c08f07de1f4c2b780fb0132178402d8cef0b3e2de46b58f3110121cec29686e38576394c9cf456f81f6000c2f08f910d69026602d80990d910dd658b833481330dd404780030bc2016c07d872316e62ddc5bc8f7f1b4235ac2ec818b0266026435a828b16162dac371856f0e4f121468846e380d603ec2a5850108a6140c1e283bf04d6005c18392c505761b1c3bb853f03823e0a04cc08f0e462ddc6d085d901f6062c01f8b791ad62dd45188b7319e23dfc00185e10aa2155c04c86b525b20a2c3e98b291e623b3c00b86e30791026604785d901f6062c01f85e1099e180404c82f107920efc12780c1260502663258e5b1706374462480c1018646cc30b824f0132381c43c875c8e47023c00185e107de1bcc37e85a28e2b031c10d46fd922228e426786f588562502379c49b01f615442ab864b16962c9c1458bf117f63dfc2a085d903164b6401f8ce1002e1d04371c3bf049e0e7a1bbcc490dc225cc4da837713610fbe00186b487cb03ec9624375811e000c2f0855d19a228e49e285e10a9e155400180fb06ea516c5bb437581f6000c2f0849b1696516435f408f9c12000e2f0808f1882365c2cf8003011e31042a08c371efe016c1ba86c887870a2c8e8437581f6089c0c583e50789023e00183750bc2016c36b83ef0dc61bcc5b98b771efe368436486d7153e03ec11385d9031624d476d803f011e0fa400b83c28de717841f7859e8d7f54ec374874b0d7d1ba640487cb02051b8e0d984d1018e34dc7aa8b7506c2143c6ae8a3117961c6c38c8217043626c403c855388da06ea1f7c0030bc2016c36480fb044e154c49a8b7707de3e3a2a9c54d0aa6089cab789350b46288462f46db8ffa06f46f046d7aa7a097c30291252a851b0600c8f548bef009469b40df81be097c3028d6f2a850a2e1b0961502b320243e387cd0207143c5e5406182f2474a012cb7716f235dc6b580250d45000e02d80030d91010649c893510e221f44718820804b3cc400cc50f252d000e020805b01f6089c0128b7316ee33c46d08d770316063c0ab8935007e222c00180610031000eab7822723ca19743518ab502b22e1400180c30c2d006614581030d0600640ee4061804a2ddc6bb8227126a03ec1ba8da103162de46b58b731efe0104798868b0bee4f62012c5e10b3e03ec02083750bc2016c2a586c1057600940c5818f026601ac03086c70eee0704a4046c7a6ae52aa030c22700c21d046204025844e2ae455d8f411efe33c45188c3f2ade055c49a887100c20a2c3288d6f11c62da46228b85004a19fe28183c4804b2084595856f08a212e4249867f0006556c1e1802503ba143c66085bf0e7e26c233fc3c50c2e03241cf428b8ffa05e419b404180b61b1c02040df927224d443e8d6e80831784020828b0316063c06f867f00b61b2236acb791ad654ec5bb8d770d461b4628786bf86c22f2a33fc1350276089c76d8ecf002e11fe8db859e81bf17841ba828b0316063c02d86c90a9e037c7ba8b791ad654ec287836117cd037e09a906b0032005c1138b2708fe30dc7bf8cf10786037c0ee447f844e55bc0ab893510e2381c45088a3176a0772145c5e100b60a2c36443e3882a0e84729428b9b422ddc7a08c3f15723dfc113956f02ae24d4438847f0aed01061ba85e10bf61ac406384d10392015c0208921216e17441458bed08c230ac7aa83610a1e41e2145c6b1031604d40c780792ac629fc06384d1044e0a2c7aa8d370a1e1f441f1867e85170a2c96846ad9e8230fc368437586ea016c2f086ad0d7e1df43598a1b0d8e4c8a35fc05b0d8e1afa369ca3b29611afe1ba86c116ee36847cc86b28d5b0dd42f085fb2609181e6888c73069d08a629f8d110a5a31cc6e38f0f04ea08a21bac05b0bc21ab426786d306ea1afc2fd86068da71ab42f084cf0d66241489b46ad8d5a016c1ba86c70da50dd651d82c106e91b4e3568a3b00b6178435f818b1b421b4c5bb877d01560b4c40c87ed09d20cb2369c6b10bc11ab602d86ad0d8f03ec3644699a76a1a62351d3750d451ab602d86ad05821b1c3be80ab0d66328c63986d1188215040c5813323a61fbc01780f106591b4632e86c88d8f178435886b311da)) (q (ReplayFast.packedGroup 6 0x11fe0c5860100de431a162c1831882365c95141838af21b0a06cc22d1269028e00180210276013c0c18ab71b423d046c08b77187e1acc47680d9126a24dc12f822d2a46212c42980a30ab605141fc40a380061dec526841f09d2361488d895b105231cc1d28069014635449338412830704ec010804f0316063c03586b3028a05be06c806882770084226804f00420a740018a4f11260b14166877b149e13d43ba90471ba5013e256855d1b7e013c256813b03d2132c001818b031e13dc0c1813515d62f6423f836309ae18140b7857889af24e40b7c16f188111fe2ae87d703921684287836116e21d847028d550e261c44148917d142107a606384cd039104ee26584ad0aba013c3eb8003004207a409d8ab71b4238146aa8bf51ed6143c1b08bd70e261c4414a82911422285409a850d113e38744ed413b809e12b40f484cb0aba00840c5818f027604d476780170d92089c23f44cb85da013a256c04f004211361768538809f113402786b28307180430d404f828623b40c58ab71e8238147258c3f1e9645840c18937126a013c38f88510626097c538444d8006008430f877b01920154042818f1e8230fc359865d0a6d032627a95550a6d00de2ac917680430aac70482ab0b9a032415c80030ef600dc01044339e1e500c11d8583208e58fca554037806e0b040af812b11da24d462085411b2e01bc0c5860102724b1a01bc14302de062c6208da10c7649245bb86510509008615c84330582000c3bd815f0192173415c8433011e008401b443380061dec2e680c902560ae40a1818b157236847a08f7f16ee30fc31d8abf127223b44749523148220cc1e4835589d23c5a036ccfb00da205a172c2bb0316063c099806b047613c458c925904b20ad2110c2d3180615d42788e3481930ae402a8221010a0aac35980c909ae0514a8140c985ca0ae41108055010a0aac16c800323f61acc3bd812b29ca063c7a08c3f0c76132c0af88811ade2e1402a8085031e2ae46788f7f156e04ac0a1865b078a0f2430b80c906aa19ec53f81cf150d0b9615c822100aa021415582d9000647ec359812b11da197461b8c41186a3dfc67885411aaa01bc0c485a70cb64c541e28a7f14e62e1c592861706261a041cf85032331088609582b9000608842e681ff1486015421382d100ae1612110c00309ea04ac15c85cd11da08843bd82d914b6363c1688145060618ec1568c3718823dfc2a0818900d62bbc1e484ad250108862e68055025605fc32441f9a7e22134068416f8a82365c27b828481e3150485a40d19062548a036c703090101160b88faa803b05c4098800e8007000c15586b3008a007439480030bc204ac078814302de324c47687e500f201b431d8c41186a30e42a08e4b1aaa28c401a818b22c2060c27980e9062629fc0688b9328ae55a44b885f9139e3cfc2b48a1482df04ac0b781ff0556109c15c915082df03a407d80f90866454406390a721a22fd49da8d7701bd03c602280030572151c1b785e101e223b431d8c39146231042a08c371efe0074394812b006a05bc0688611122a07fc0c594e5027201ac03c940714fe12cc61486e082df23b431d8c410a8230d40958895024a0e2430881ff0316109c2be8133225903c6022800305560b340b7408f91da18ec62085411b2e00d47dd4045803a13442f08045003a1344482404581be367401ac9150cde433200ec00305561acc00182ab05720b4c3be87290156328c2a3836f003a178402a812b028603c4047818d031603a407a82071d9e060c01e80450d1e044c3f080350dc224e46b281de806b03c40a1818b01f63d64095887110fa20840ef8b771aee24d446f88f105ca2fb200ec01d0bc2015439480ab000604ac1b782ab05721df416386b30c721b8c31d8501186e310461a8c391efe353c6cb8e4b1aaa28c401a8a6110321f143f7832d0966166c7e3855703f2280484c403581561df43718259058e015409587f50b0e00d4949820f056a03ec2f5844d0792525c1778221070d18e647888ed006907e639485e112e61c6438e81f9006b163c163877d01561b8c8728034803b000c00e85cd85561aca00ec01d0bc20154394800302860aac078818b031a03a407a8ecf008a023c1b78547040e2f543f0868e8227238c1898690811f04ac5e08e4b1b2e30d404740f1825636847a08b77187e023e0ef8040803b1cec39480ab011e03ec07c801c811f023c359808f0e7617843948003025603c449c8c37186a33c47258113057207741b785470e462f54385870f0e1a00d4476868c82271784001812b01e224e461c8a31186a3554725808f0e761ca405584d90a8e0ae45ea86fd0e161c34388803511da28344f6832d096626ba078c08f0e76178439480030e660dbc2a382b917aa1c2c387870d0de200d4476863b0b9a1a3201ac0ab0dc6160c12c82c719461fd408991d301e2499c28b80350c72564c48e86a68e67000c2a385e110fa21c41898e0718d62084595834709b226a439d87290156000c09585bf05721b8c2808733166a1bc41cf83c50a511bc647886f10b9a18ea399c73b01560ae437185010256310463d893511da1cbe4ee89f2843303a407a80fb01f20c245828b0b082e06cc02681bb04311cae4a483088e531ca4395867181f619c2194c643065216fa395c72900061784095888b00aa) (ReplayFast.packedGroup 6 0x4cac0c480c3227a2384ae640c38006021c315851b02560dac1b680510432062432c95270d5603040618bd0815703e4047c12b2aca000a03dc95b1b0d01b629e8d2708bd010e2ac8dda80371dec00d90130af6137c4c5940f2145006e4f08d7b045d000e00d80fb01f2000c364402181f21b22001c2ab1c120aac021808f003603e407480030ef60084359807b0155010e155800300da04ac047801b01f203ec07a80e90ef6290423386b311e224d462085411522365c0ce81450ab2386469f83f90b42010c1328489120501b615585cd00da023c00d80f901f603a4001877b148207e403d819d8fea0b0440c407b9482050c111819d1882492431d8d6f00f62f7c2598d9e833b15046cb819c8447050c17341f98842410a0cec5f305090426835828480db0aac001808f003603e43bd806d01570b040af406d803603ec07c808f00061dec52086b3083e050c0558b771b42063403595eb00d902ae00d80fb01f2023c001877b14820d5429a406d9b0a363c4c4806c811f17f4001812b0042042418188ef0ab624d462085411b2e023c8bb85a11a7e19f425a866a811f00840848303003603e407d800305561dec16086b3011e13e40559419047104261558021003603e407d80030ef61acc04782d30ce65064084858318e62c64819410985a61dec0848529163210ca06cc55d02560364620893512722384797816f868a36c206cc5411b2e06341a292a2807f03ec07c8528806b03d407485411b2e1a647dd40218ce2006e0018021006a006c01f878122ea0f34296403f807e4b140018021006a006c704806585da05ba01fc02100361134704401b8006008401a8223007e11cc11181f9033a036400d80030286421c0c58ab71b423d047258b77187e0d8433c90df00ca044c70382848447067496280d883f3067406c801b006a008400180850f0200fc0fc822304521ff436d8d9d05c908a68108d630ed9088e51b84b32216446c88341f98f0224840fc81ff946e1b944ac852d23ea3a5a0fcc781146e45e487a41d98a5645d2042c0c7099a02140c78f090a1e0d8455d8da11aba2fd410d88090e360a245f4419d806a0084001803f02dd060e11386c882df14b448c8fe68277083434f8d1081b3008401f8538814320243e886e917ce44942db403f85da006e0018021006a028409d801b007e1acc03c80d882771dec09bc52d22e903663bd82c7026d01e67ac81431b423d045bb8c3f064a19e486f94cb25d2153c03c40a180364b1401f40799cb6192c410865101b1006e01f8055010a000c01080350d661dec0c78f41187e19e486f8079012e07fc32982270c0a251c59580a100360b3409bc7f51ba5006e042818f156e392c478814509e6006c3f080c98abe2f2a03cc05500061dec0108035053a14dc03c80a187f644ca03cc6b3028600fc042818f1e8230fc33c8ab71c0a2ae47bf8227038a24d44718d6f07a6157c4a38bcb1656074c3f0804f851e0a54282823f073e0f1201fc021006a000c3bd8fe713c2116c359803f03fe089c295403f946e342468989fa806b00d4010803f0006292c027807901922adc6d092c51c0a35545fa87810d6a1f4c1b088090a1e0bb45eb87130e223d2c48682bb027602840ec926704ae04dc6c2895b0c0d04ee15d8781045101ee03d921281a304e41a3868e819300d403c804f004200fc001818f031601ac04281330f021ad43e9847f1f32050c9518b791ad620241b0850f05da2f5c3859063268901e62f3804e806b00d46d08bf5156e392c010803f0006013c03c86b5028a1f4c1b088ff10121a54063806480f3292c35a87d310121cec06384f900b3446c4f1404f807e382201ac021007e000c52580350f0213e488d8c1713c500d6010803f1c12031c02786b5006a1f4c40490bf17f5013e00186b508823e6427a80c9224618dc1c2403f800604ec02c8079007e1f4c476804f156e36847a092c51c962fd461f8361235624d403280a38a0e1a32027c03f11da01643e9807902760084001818f08fe02146368183186a30fc7258d551ad60d848d5850f00ca2f5c346871106263964506855113b500fe03c80590276013c0108003007e36847a08b77187e4b143c082ed01a2372415d878102f215d405181d904ae04dc8318ed8826f13c4111934081a301ac05188ef0ab624dc1b185a081470aec2ba9480807f01e402c813b009e0084001818b031e180401f80850f02028c477813719c20b12051c06b01460bb415d85750475028e27282ed1a2101e601080a300f21ab403c813b009e00847cc818f00d605ba03cc0a300b204ec027800300f236845bb8bf501321e0427c80ab0b61026606388090a1e067203cc0a3009e000c0c7806b00f21e0427c85b080f3016409d818f0316031c03c836111de156c33a8137276a143c5f387cf101214648808bef0c0a213c63e407980f20164063813b031e01ac0c58003009e4f6405a80c30132089c0fc8fbb0a1e4a5c404957b0a322fc447088e719e203440ee4099a07e107c34d407980b204ec0c78079018e062c01f84b3095a0d842ad81371eaa29fc04c44ad8006333427784b30276062c099804f00424f6406184ad0b4607e61138b7316ee33c46bb81dd126a07e40ab44ad98e6107c6a88e3e81470bb402cc0a302761acc47682c508fe36847a08b77187e24d449b822d00b1))) (q (q (ReplayFast.packedGroup 6 0x27346c540238096015404a802f004632440258055000645cc09040238556012c02a802f120e050c9748003009600bc0948023120e050c09a81871b422ddc55b8e4b15723dfc48882d300aa10ac2a5854f0aaa02444678f75078a126c593838916964b2c741817b016a0e7c40f881d1146151c32040919222024404f856e826b012c01781290046241c0a182d300aa000c035807d0122233c00490e7031631ec55c8da11efe2ddc1e28229072a04d428192e8826b077c637849b119e3dd458490e082630cbc3164023809601547c8802281a3000c03e80710dbe17b40688d8a8047012c02a855d005e10ac09480031226007446790e70b3e0a949748c7b16e601f409981351efe0f241e2838900463a0c77f85011bfa164a00ec91305a610ac71184e11bfa43ac77f801d0262027c2ef409188560244684858b037e13b47ad84bb00c648da094c2ed0251060e625855f255a09ba094c04b00aa0254017842b057229448ae8121805e241c0258f9100a902de01789068097012c07d80f90922012c01786710006021c3588e19120d012e017804b016e444c02b81e9010902de02584d30006223c3ad8087016e063c8578abb1aba0ed473f9073043a086c1b692a11d3a073c2348335207a2b1458840c3885e15fc48885b915de14c429a84a3093e37d451688b50a3d02de02584d30006223c3ad8087016e063c8578abb1b42357473f8b772306335c77840b78096134c0018087005e10bc7e089070286061c55b8abb1c0a35748ae80030eb64634043918302861f9409085632205012e0178003016e444c02582ab008e1b22025c02f0096444a05bc02f018629440948543016e375a094c02f018629446eb8003010e00bc4838143030e2adc70287e5204e04a20b9c241052504a601789070006021c0a18187156e381455d8d5d0eb61f941759183169639fc094938d0c5a148c0864129805e030c001808714a2241c44186f50abe237c2d9412180061d6c0a180870fca0bac8c18b4b2c1a2e64086c3d31795030e0178129005e0ae404780b7800615741ad408f9f820b42017c08f0bf600ba055c4cf198a4a9204bc09705ee11ac6708b1729dd025e3258e5b162a374462494ef05f62552017c0ab005e025691f8002805f02ac01780c3000602dc0158889012e04347d381c511de043c09087fd033a0aec04a81e502e504360558003111200bc04b80c3016e00ac0358087057604347a08c3f02ae24dc087812111de07943fe81739ebe496413d410d815600bc00183e116ee19a48e840c3800622241f08b770936497c0618f41187e07d472d854d07cd030e0e38002816f00bc98280aa805f00bc05b8003011e22240e286c8805f02dc001810d0056023c444806b010e00bc0ab8937083e043c46f833902e612ec931402f8006021c0158c41187e15046b5818b026600bc3aa88090f8a0cda017c02f066d02de08680ab011e000c44480b7031e53947d38da11e82097c11688df16ee30fc06181830b1e0bb410cc2c70fea28eca858ea914663e1c39b86e483074dd45c48820816f0bb40018087021a023c16380b70fea28ecaa740b7800604340558311011e02dc001853d054d043604780031112088c3aa8219030655ec49c850f06c21f446208be70a82043210cc2190509088e11182858156000c0c78da116ee2224a72822d04be15dc001818f157639fc44494e51f4e215c2d486288447023c00188890432088c0c58f41187e055c3644223811e08640ce82d30286088c51d87f12a9d088e001807d068a02ac35190e718810866001807d00e2067405582190e9e088c55c8da115e22ddc24d920b1896167c137854f2559088e00182190e861d3c08683d317cd0866001807d01560a146208223111224dc6308b9f043208b412f828f1b422ddc2bb800310ae16a4312428f91be0864116825f000602ac188808f111204347ac85d1188a43fc5f6885710aa1184312919d1a450a168738002844702ac2ae86a3068a4ba210cc0ab241a000a0cec0ab0187172c00140ab8006015404388890806023e00188890256030c055819d1272310461c8b231cfe28c404780e301ea03ec0168089099e0dac1b6821920924364190866f1616314c8dc8743130a26bc4a2872a84330aac04780f901f602ac10c941900060b0406183d51d41086600188890256067449c8c39146202ac04780e3005a133c9a18c41164602241b6836b15ca1d6c091858d043107b612c86e2811f000c444812b033a24e462083ff000622240958939188215040c5813329ca022404780ab0572030c15587f523a613b40f6419d815604ac001888900aa021c3ad819d01c600ac2698d2d0246310461c8ae5164628c41b5836d24024d0c10c419d8006067402a40ab8256000c44480ab00aa24e46208d97044603a407a822918ae539a114c00300e237447ba422381560154001812b241902ae00183050156184404740c38006030c5308055010e22240e280c314c207e615c85348187030c02a81f900060ae415582c1191a197a0fcc003111204ac1d4410d8006062c09a93248187030c001810d0056038c0cec12b2ac9030e26980c2821b0ae4001830506561d6c168810d0a69030e001808702461d6c09588891a5a310461a8c390a822b945918e7f14620dac1b691390a3618ac613934324021b740288e9d0432) (ReplayFast.packedGroup 6 0x13474e84952361011e29b801f85560036006801f099e011c03880fb0006223c04485d915722aec6d08f7f076a2ddc1fa90d91fb20ec41b585991e0a15341279082803f0154028853900aa003426980030eb6007c00e8581059a1fd403880fb111e02242ec8abb1b2218348578d5d0436073438f8f150a025302028c00d09a6000c3ad8047003e01c407d888f011200bc4678907028a062455c8abb1efe0ed473f8a31207204d2023c00d005e0074038801f00a2133c52280fb00060224023929d012204843b994b2812300340388003005e007400f8051099e223c0238911148a163c3fa8a3312de28c44da873b296501463fa8911148a163c5198055059a10bc0618d5b2156128c809401f801a01c407d8003111e0224017801f00a2133c2ad8907028a23fc2b9924b156e2aec6c083b507ea407a028c05500a214e4006805509a6007c03880fb0006223c04488cf215a02dc0a288ff031214bc55c8abb03720ed41744051801a134c001875b003e01c407d888f011200742ec8abb1b42364430690af1aba014418f81a9231a086c989871f1e423c544ec8561048a2a9a00fc00d00e203ec001888f0112024426780b7003e2cbc5ba8abb0b3601bc2d385570aa20f0c952824f04d60db41df839f2ab62c8459285ef0d7229cc01dc2fd0c51007e00f8071001a0244267800301124a7400e82c1016e00bc52880fb111e0ed473f836d07ea0ec41b5812905e6027c01d88190f8a411c3738329016604fc09c80ab012e33845b88551162e35548cf83348077000c980808902ee00ec1a38ae2813f0034038800301120244267801f253a1c9a048c02f003e003403880fb0006223c0448055120e1d6c2698539202617642428ab91576364430690af1aba0ed473f85ef0be217b40d4918d07ea3bc4ae685bf15c6275c1c8824f1431007e006807101f6000c4478089119e02dc00f84cf165a02445ba8abb0b3601bc2d385570aa24a92048c00d00e2000c044801f099e03ec467888f165a0bc4179904b016e0ed473f8a3101220dac09493430652048c0c4809f01662adc2f8804d0fb2392c31484bd0d21048e00680b71cfe04a400f807101f602440018089099e233c4478b2d027e04e40be80aa8167000c0c4809f156e17c41ab403b8006022439d817728f22b8c09c809e803f007415c82c100e2233c00680fb0006223c044802f00aa2974217857d0eb6134c0598d5b15de2cb424f84a105de048c73f801f25420adc15985bb24ce09d413b803a824703ec5978abb078a0b7c0c4401f803a411c37387c505722bbc242800d00aa134c001888f00e203ec46790ad0112048c3ad80b7076a39fc1b5862b271a1a2457183290272007c77b417780061cec3b9862b1cfe0482038c02f00e2003401184cf0006022418c413586da17a41b541298006223c04487430bda18aa090cb751576166c0c4854b026602b2068c2c10ee60704058949e815b411ca55409f8006062455b8da11c962ddc2cd855102ee192c2f793488123000c44784cf14624d0c6138089076a0dac4ba8557064e26bc2cd894516e22ddc11a8d551b422844507868b031101c60068023099e000c4478089003a00bc0488a45247e367c2d1807101d203d45ba8ecb076a427a048c00d004600bc4838ba300e3133c001888f011248fc6cf85a301ea04fc5ba866f0121008e04f8534801b00740178003001a0074001802b005e29741668409025e0ab200ec0030046022400e814100e20344056805481a3000c011888f011200741ae8abb076a03ec86c8e7f15723dfc3ad84d30c5a3f642d48f0480e3007400180230112050403880ad8ab2259a038c01d0046000c044888f06ba2aec1da90d91cfe357455b814100aa1d6c269851b05d219c431681fd0c563f645cc821d06da148c2348309160a2df420b8d8d1baa180c1a3839704962a4a011c01d005e008c88984872609008e00e807101f640846d08b771ae60074001807101f6408455d8e7f1aba2ae46788ab7060600bc0a080550882008c043875b120e0ae48c18ef5212a16bc8098533090a02b406882fd1e06189c1e9855f0cca093c8e240ad8006021c01e85f1039e2a1c18e83b7070a0dfc18a80ac81a3000c04380fb20422aec73f8ab91efe4c4c2af83c507a6093c13585a9238a189a038c02f120e048409480f90d9204d407c80f501d200742ac814100060ffc2cf8bc116e22ddc7028d811b424ec470c8dd114fe2b54038817b1e021c140f085c301a223f428495f082f71f6c3f085470dc101c6228845500e104d600e8559028233fc0014129803a4c14090c02f003a0c0c21b9151013f0ae429b4071803a156407c80fb01ea03a40a0800300e208a46698dd116e22ca45a58aeb1c0a360498684950e0a0a343ed82528097341c199402385b2518a00ec00300960154011801d099e027c2d18b751cfe049ca29409f8096015400e84cf0006022401789070286367a048c3b5162e2c2c1b694ef08d620f200ec02f004603ec4d080f900960074711853b09c237f48758df4803b012c02a800322e6012c02a855d005e008c07d80f90d9200742cf804b00aa008c07480f501f2050c3f280910aba2dc47028e4b1aaa3d2c149809f1ba23aac57584530f26094a04fc7e50286000c2f882070d1d02462ae8455097225d42ce8b711c0a355414981d71422)) (q (ReplayFast.packedGroup 6 0xfe0068023120e00fc030890f086e46d2030c0f901ea031c00e8f6b0d922fec6cb8061068a3eea030c01d018e000c7b58bef1aaa2fec5818ae50fae157407a80e9010e0034118824d04ce29dc1328458807f00340118437007e011e51f943e807f008c0068303122600fc52593c4807f000c043800d0046241c0638f6b17f615040c381330606244c21b82b91c46138c6fe8278804700fc07c80f500461b24001888d01120074095805729ce31046cb8108804700fc01082ab007e03e4011800d14820184023803f01f21b2400e8003010e38647a08c3f1b422ddc0a1812b157e18eca7388e910fe1a1a023c00d0046290401f80f9008e018627c8bde808f000c043801d173a00fc07c8023001a24843f88a41008e34247e78a32808f03e429d403f800600fc044888d031e36845fa8047006a453c030908706c22bcc3288c1280c300fc00e8023260a00740018089111a5394116914f11be00d40c78f41187e015c55d8e7f21fe11e442b85ff2215011e0238023007e000c044818f1e8230fc03040799632363a030c057001a02ca02bc63d0005011e01f8023003a011c02b8084808f011c01f806100f21b2204fc1dd0cf618a203cc0790039018602386c900460034023801d05c61fc451b8e54807f027c01f8060813f0aac030c023001a018404f80b38efe0762055c77f14823d9c4e382da813f003403084f90046025e520809585722f7a048cbf91c0e2c94325839d03a208fc14640718fe224840f940618006021c01a8023008e00740c78da116ee01c4a728fa7045a4c1446f800d0046018447487f1077207ca038c01d0006021c0c78da116ee00d44398071045a1a1a038c01d000601c42ac840480e300740018087031e3d0461f893511be21cc01a80471b422ddc006806111c61fc492a81f280c31a1c00e4047803a000c043818f1e8230fc6d08b77025624e449a803510e61a1c00e8003010e063c6d08b7721da2ae46a7800d113e151c02384c3020e312494640478006021c775801c8047008c155803f85da1b22011c01d0006008c044802b01ea03642fd402b800602246a3801c804700ac010800d0056293400180230efe13e401f82d310320f543f5403f803a351c006802300560c0c03584f90efe293420f8a1d04c23a347ea83851b1e002c0e5845d0676249439b8236806b000c12f887f29c900ae00e855d025600ac643800d006a13e407482b90606107c00e8a1d0746011c3278171009a0c3c18587ff1dfe00fc605404d883e44241bf4047883e000c0358cd3070e0e148a4830f067616d201ac0f5025600742ae8003010e0ea401a8c41126a23840b7914880570ae4181800d00461dfc169802b1946107c2d2402b803a01ac6a34023803a54b4001401d803a14e4176800d003a011c166853900461fd43b28dd28047003400e8a4f008e224c01180fb00060154043802b085e241c0a2818908822ae47bf861315760ed402684c7157a0bc40d3824f077e0d943338f7c809b00ac006801d149e011c449842f120e05140018055010e008c07d88ff004e14bc2208189156e360473c8f571cb6157c3704047801a0074030800d00560074527802301f6000c02a80870606011c48381430fca061c55b8e05009a409c305404d949e1352015c00d003a293c0118003009a224ca9b802b025e14e2026c01d001a0134030c765227d0136001802300aa021c2ec8f41187e089c69680030656008c02a80870bb22ae47bf801d01f6003421384f5044e0a84809401d8556003400e82b905b21bbc2d684c8805f11940dd401d8556003400e82b90046233c07d800300aa021c0178047120e051447f81890a5e009c55c8ab715763dfc6c08e7f0c26178c81c8e791696396c5e584110a461d442f78626808f10bc821402f801a2964168830308110076011800300aa021c00e801f911a071200ec2b900060aac0068a5b05a20c0c1ea87f31d5d00360308047099e0184006801f009a00bc10f806100e20134006801d005e122c0014047808e03ec00f8eeb00c300340018755003e013402380fb031e2aec73f83b5003a0154030888f09a64a849e88b810c1a0ba4291871f06c23c82030c00d0006011c155801d005e00ac0978fd6808f007c026800d0006011c030888f099e02440939453173e15045918d97031a0dac1f58d3a8123011c04a806080e30bb4006401f809a003400e802f0006021c0448055005601c4097801f1b422ddc245859e803f007c00e8003010e02240158071025e038c026800d00fa062c1a1850f06c22f9c385811080e3000c0448061809a0034017880280a3079415d8e0f1a1e09cc380921d05610136001804d00a203ec91f801f009a014407d800d00061d5400e802f005610ac097829b012201c40c78da116ee2fd404c8061101101c6048802f009a10ac00f829b00a20074001802b025e00343aa808700c220245fd8d9700e2244c379859e80e301440068003009a0074017842b003e0a6c048807109660842048c02f009a10ac00f829b001a007400185c50a3901c6017804d0856007c14d8051003a000c015812f001a1d547bc80618f8a1f4c030405180a203e400f86c880a30134001923f005e2684006804d0006007400f829b0b8a342a026c003001a1d5400e802f00aa021c02380fb02da41ec4478abb0c1a4f448578e7f0e3e) (q (ReplayFast.packedGroup 6 0xc446808901f23d8455d83b506d60c7400f83d50012163c49081791f5a0f2c20d4021801200740068003005a008416384f91dbe043c0118a57120e00d41c1941d23d900d60048021001a008c00e8003005a019c0304023803a000c004802d004200341638edf021e1dfc15c8a4d0cbd0086004801d001a000c0108907006a008c1c186c8806b00340108907086e00740018087001200b407181810c7e00d40a283830ae62adc7f98d8111be016c2ad8c051ff60fe201ac00d14ae10dc004801d00064f1464d830f0702033c6a84021803a000c0438009005a038c006818f1e8230fc010810f07aa1b247d882a5081e237c2a5841f23bd008600e8003001200b4071801f001a060415c8021088e04f200fc01d0006021c0c78f41187e36845bb82a5260200d42a884c3003d00ae87981f4804700740018009005a003452b869680430034526841f0012000c07b81f11295007e00e80031f0a192c8df8935126e08b48794009804203ec01b8009001a007c01194370056025c05780b123ea083402140b185da0022057c021004603ec0018089031e36845bb8abb1cfe357455c8f7f0012007406384cd03fa086c10e81d30b32153c2eb82ed0a1e0d8412785a916022f9c3ac8e068087244451689e1221a45d2015c02101f600aa011c0090556003400f842b0012000c525946a803f008400180230112007a011c023001a13e40218097001a53a204bc2ab001102568fa80b1103101168fa8d1109c634a2004c02101f6002401bd0211b422ddc6b9801c801300340048a4d006e1dfc0228095012e0b4c48388192b9e02bc8fa80b1a146256480089c0815f050c01080fb000602240c78da116ee2aec73f8ab71c0a2ae47bf801d0aba182c7a585990526115412381cd0966142411c9019077e02bc179835f007a374453d945e812f00340048a4d008a025404b80b1004200dc05b84b3015502de0018089253a0072058c143004203ec0018089031e2adc702801d0aba182c3f28172812f241c04ac021008a03ec0018089031e3d0461f8059844e34b2022c00d006e1dfc00484f9007e02ac021c021003a0f64001403f949a016201bc00d0012293400e80210006021c0c28ab9157636847a08f7f076a2ddc61f8037099a16642a5855d007e33443b2837123ea28b461889bc807f007407d8003044e223422783c506d624cc1c49498806f000c010801d030a36845bb8ab71c0a2ae47bf800901f6003401b80232b3a10ac14d89070aba1f940a18599052612cc01f85010a12117c13e83be807f00742ae80030042061455b8e0502861f941498f4b0412074c0e88da116ee4ffc55d8e7f157233c404380fb001a274c0668457184617bc574879304a61b841a385230c62224431640378006008400e81851b422ddc55d8e7f156e381455c8af1010e002407d800d00465674483855d1e961f940a1859927fe07440e781d304120804149910329e600e42e082510a362a0c1808bfd0bde2242011c0030042038400e4009803a008407d93050012008407d80030112063c00680231b422ddc00e803f0b3212cc01b8096807f002401080fb000602240c78f41187e015c00e88cf15723dfc32d85e3156e392c00680370efe153c2aa8c2b1cb641ac15c890705a60374291836f0b2e573ca0486e08013003401b84f9004200fc52b842b120e050c00482ef070e01ac0118094807f00dc00e8021001a000c1ec8096806f007401088cf01f600340018087032a061455c8ab7157636847bf8e051cfe2ddc01b81410ab240e46ed93ff13a612dc266840704121d443a282950f2e0a3201bc037003a008446780fb0006061455c8f7f1b422ddc55d8d5d156e392c04384cd0bc6196c2cc854f0aaa30ac6ea906b158600fc06e8523057240f4109821d039e074c14486150c861a3a01fc021000600740ca8906806f00840068003003a065404392850047007401080fb1a8d00860218021006e010c022800d004600fc87e80b1096628aa058c003007e022400e818f1b422ddc006802321fa01143b68ba2806f000c01f8089003a063c6d08b77001a008c87e8045006e2e8a021c2ab008a003402180b3007e02c4259800d0086011401190fd012902c600e80b70ab200fc00180891e6602c2021c01d007e133400180890162050c02180b7808a008c00689a1122200fc87e89408163008c4834045808a00fc00e80030112193a042d3ab278a446c64d404580460c0c006803f21fa244c9e2403f800600fc2e2800d008a13e40118a570efe021462d8060810b008c0068a57008a13e43bf8d8f12de3d9c01f8143003a157418187e500b2021407c804d05a6120405893b2810b003452b8437128210dc46f8c9b142a0c3c64480f1070d011601f80030b8a000c043803f0286008c0068437003a295c02280610ab2063455b8d811282007421b88df1b120fe4187831d1d160dfa030c00d14ae2e8a022c00d0046295c21b8303008a250407c80e3001a388c2718dc2808b0c0c0018087007e008c0068437008a4f1446f8c9b1aa220ac18790bb0b660e043738174808b00fc0a18003010e061c55b8023001a10dc08b9229003a15743f281431c0a0a546aa8e4b001a000c5098695142a273c2f7947e807f008c0068437008e003401f84f9004610dc00e8303122628741d18171008a3bfc6fe85110b25) (ReplayFast.packedGroup 6 0x157409580851afe02d42ce8b7116ee38146aa8d77142a4d1c509892f229243cc4e689cf10e6386c628825305220744a9740858006046c21181a1133e0c3488495c081034e34995807d8a4601d63a8862c80df020403a8ce080170aac005406780061ada030c0030d79016e0958eba8017000c53481f90016156c09588ef001a22244988c37188230d46a78d971aaa166c92f84c504c602fc004400b80060ae408d800b0596108c0b3800d001229a40d0806b111204ac476892f186a35546208d97186e353c0fc805b017e167425c84c504c5016e0018889025623b44978c39146239fc6208ae5186a046c00581f90a9629e4268875b00461a2410d858d1951015e4448a2e8087000c53440359b7a0032005c2ab001500c600186ce8017000c534800303f21574095800d1112002c477892f188230d45488e4b1aaa00243f28153036240b48cf86212976389c08289752bae102c1998b131649002e00181f9057200c4006888905ae046c095855d00121f94476892f186e30d461c8d55017e39fc5188a13142a272c4e689cf12ea3d4401a8f132656198c17c8e7100164b5201ac00302361d3c9a185cf0c8900c60fc812b0aba13440188889001204ac2ae88ed202900c635988ed005b48d469b402988a2074424686fb12a5009e33e94708047313c9c68205185100863a29514803f475c6c7837f0ee2120200ec00305c210e452d9064802312fc84e400d80061b32004c6bb0007004400185c5001a009c0048021003a0a6400f8d10803b00a400e802301f60044001855b0a1e0d8401687cf17ce0a94974807d068500b600883610a1e00a400e855b004603ec00182a50b3e4ba403e8b79068635ac9b78be68053009c0048021002215d401482ab1a2100a60048027057600340f384e520dd009e00e8003004606146d08b77291a0084001801d004606146d08b7701f600a4013801100120034016859f0a9a112a016c003003a03840114029803a008c1f28003003a008c0c28f41187e36845bb8ab91efe009c0088087001a0aac062959c804f008c008801d000606146d08b7717ea0262011c01f0d9200861768010803f0aac008c009001a007c8a380310012007c006802d120e295c00180230112007401080fb0052156c2b9814511fe2ae455b8abb0a5e009c7bf8d811c9639fc3178f57127e2d041fb83f91a0e0e3c1c692a518c63d243e290471dee18cc37381c11d32190c41580110b9100a6006802d001200c452b801f0efe3d240218031001a00b452b8023003e1dfc00482c70042000c7a49047038200d4219839b03aa0a8c0144035801200340168a57003e3d2482386e70f8a008446789070006008c04480fb09662c64699904b0a02144c01a8057165e2ccc1da8f410312169c0378133254a0d9418e8413127a107202bc021119e00b4483802301f60f242f18e5b00ae23cc47c882080af00b448380030046022401080fb00ae4a9409f85f11c05015e01689070006008c044802101f617d409c8ef6806b007c0068b190a02008c0018021119e03ec00e80890966412c016890708a2155c2cd8b7316ee3dfc6a78da1078a196c2d3806f1ba233846228b2912a64ddc1cf4031801a007c0049147005a007c004800d0572295c7a49047283a007c004800d005a0ae452b8f49208e25642e98b18805b003400f8009228e00740018023111a0294010402980525242011c00d003e00248a38021003a000c004802d025e003400f84f90efe008c01a8348804700740118009003e0b1c00684f90efe0084001802d025e3b7c5af83d50fe607dca5281e70b21008e00e8003001200b400f82c7001a13e43bf8021025e3b7c5af80d300620aa4011880f07aa0afc68d822106f211f402b86a9123e4bf202bc00d0006183c43489c2807f09945098a15139e12345ab4023801a007c3bf8009058e197c001401f803a015c0118009001a0ef401f80090006008400e81851b422ddc55d8e7f156e360404380fb0ab64ffc00f89071f0a0eec3a8837a803f03ec00f403f803a00fc02bc00300420a1c0c24043a08e25646888d850946361a01fc02300c200343b2802101f6007c01a8023001a123c01f4035801200740678002804700740108003030a36845bb8009025e52340164021801200340118a57006a008406890471e9100860068035057202cc01a8009001a0084021801d0006022407c818f1b422ddc92e8ab915e2008c48381450efe0b1c2ad8c0511fe522425980271c26162413781a31c6a4c2411d4043801a008c0048035058e1dfc02b941901a2010c8238c7323a60acc93382592741015e00680350efe008c52b82b9010900d602b86c90046015c0068a57120e008401a805a80c30024160800d0ced00d607a80e9003a13340018089001a523408b8d9f16ea04fc53f8dd1159200d401b405b803a4b140104057803a120c01040378a8e0dbc37040359cfe357400187450949008e0108009001a008c163877f006a015ca0c8043006e0074844800280af00340048003111a022407c818f1e8230fca929146806f0a64294845e806b0034011877f00120b1c01a9419008631cc01b9267272e4e62021c4f1206500de006877f00120b1c0568eef0382096476240358006002400682b904a9008e00e8021000613341f6802100461b2400e92c900ad008e00e8021099a))))) (q (q (q (ReplayFast.packedGroup 6 0x33842f782fd2a261a32029c3472326052402940ad8c3a01bc34683132291020662c89b480d30344639808100d1025e085810514aa024c6998474811b010c2a5800b0216024c2ae8009001a15442ab8171011a089c32e8c37188230d461c8af11efe365c7258e7f012e02b408083d30abe0f241e285a30712118c896802316ae192c2c488950dc209bc879820b271902b6526800911da089c0068eaf0f8a1bdc0568389078a03fc103868d0d2617c404740ad82160974209409780160234085854b01261574004865d186e3dfc57882270aa2155c04b84c509a22d2c09080330366038c1e483c507a6157c2c480f2812f002c085854b012615740068889011a002432e8c39146239fc61a8e4b186e3dfc476822702b605c4613809707920f141c48413225a37f444a8d1107a6157c3fc809b80461b8204bc10b01c603bc07f85d5030a01ac3ad862d136a1a242d58a09011e1a4a049c10514aa16e426d9012811b14dc2a5810b02e215740ad8081031e066a005c2ab001500462f8815112d62d02007c1330ba9002e007800b119e00445bb8d77011900460088f9b001d02367198042801f0aac007404d8246051404d8257030e48ec15a400f801e010a011c557023d003e008800b004602340d788cf11da34b461b804d0126025c15c834101a21dfc0b4854b0aa20374056870712be03348e98145046607941518177001d0376068877f02d2152c2ab80ad03821c2406685bb028a037437c823301c64bc204bc00b119e00446968c351aaa392c6208d97186e3dfc04688ed0aba1f942cd8a130dee130425a89cf0c1217c40a786948127002c467801102ca34b2026c00b119e00446968c391cfe31046cb8b23186e353c446808d11da13340458f8b0b360dac9c6829705ea155c2a881a1033e483a011c023008500fe6fe84128047004404688ed0c76310461a8d971aaa008c2a382b9006615743f2859b14262854132803f09721372019c111024200cc09e4023811a23b4005863b186e3dfc0d781b101a2056c01182b9009a024c087809704ae0334402847b18e606e2026c0d10216233c0cd85d5027a318c1e2833905de0e241be804d082506e60fd8eef056a138c257880f101627020d8c00b002202344768ac0835f0aac006409da59218ea047d3d7013900461558043011e0154046800b119e23b431d8c37188230e47bf8b23152239fc008865b033a0034446808b271a2e0414b803714fe396c2b08b40833b03bc0d7401181b200340ce8055011e022c04688ed001618ec61c8e7f111a4e3451888cf0eb6004477a8d590d12490c01b419d8572410a047c2ab0086023c09f8055001a008c52d82b9206d008e3ad808d0016233c4768889125e30dc61a8c391efe353c73f8a310d12008c28d8011004e151c01b932b161a29fc72d83d701de0e4418383c6811f04fc02a808d0016233c3f282b901aa023c821800d11da1d6c444892f186a30e47258e7f14621a24011851b0a8e00dc3218a7f024b0524349408d8556002203ac2fd19c10146028813c80170aac005405b942a0fe442e947e8017002c021401f9ace18ea005c00b00b607e2005c0430282002c02f81f90256007c0ad80d1001a0ae408d8009011223b4035808d099a223432a8f8b186e310461a8c391a9e2c8c6cb8e7f06d64e3418e859b0a96155c2a8811708260e241d281251246212c0d089cd00ea07f47a9819c834327cc01b846b1cb5067e74e8327033b1d449954075865e01d411a408d81a211dc0404003800602320cdc0031875066600187be832f000c27540db8006036a0cac0032015064e00186d88323000c357418f80060f420c6c003202d062e0018e7081ab000c06a4189800641da02fc00300bd061e0019334830b000c9e64181800649ea0bec0030b2905ee00195c082f3000c0cd41778006521a0bac0030f1505ce001930a82e3000c6454115800604520b7c003193105b6001904c82d7000c86141638006058a0b4c00305b9059e001816882c3000c0b0415d800638c20adc0030595055600182d6828b000c6a1411b8006046a0a1c003086905060018422827f000c21f40938006024a053c003014d02a600180a8827b000c7b64139800635c209ac003032504be00181988253000c0cf412380060b0a090c0031d11045e0018f768223000c64e410f800635fa085c003085104260018442820f000c21c410580060b8207dc003059103e6001899e81ef000c16740f580060af2078c00305a903a6001843081c3000c22240d9800610b2069c00302d503460018166819f000c73640cd800639ba062c0031c15030e0018d40816f000c0ae40b38006056a058c003032d02be0018190814b000c085409d8006055204dc0030135025e001809c8113000c0d04087800632fa040c0031afe0e8c211841306e632fa026c4ef18e5007e001812b0016017c0fc855d05720b5c004800d0fca23b404384cd096e130c042806b003e24bc61a8c391aaa39fc0408a12803f000c0fc82b90236002c02f82d70012003404384cd010a064c6bf83a3013a130c25988ed0fca04ac211887310fe01341b984131c4614a4254801f1026270c4a1880504fe08f404489f31396273c82f40898006002c02f81f90aba31ec6388b031aaa0a4450a8a13139e51fa043c8ed03f2157420c800311da1f94005805f03f2) (ReplayFast.packedGroup 6 0x25d43e9850f0ab63ba42cd84c506c22d1c3708b8b1cb651dc1c58207078900b601780c9001600b40888179030f13846884179a0c603d499d402d8032051c2ad88ef00ae089c0164147819205e208cc38b1cee045e1f981510665032600c88ef00ae089c49a8c411b2e00bc0058f9b027e03ec32b82ed14a9015e00586c905da0064064805700a9032600c80970ab603242fb800c80b700bc005805b0012045c088812309f20bb437f4117801600bc02d8009003223bc0498227126a0bb404c813f149e40da049c00b0d920bb4004405b805e0064477805b00aa156c049822726a1024e0b38143032a0024176811a80b7006402d802f001604fc07d865714aa0bb40bc405b8192019a017c019005e024c0a38061030e0064049811700c2054c3f288ff005e051c2b58043018e072440484c317f62fbc5818a911aaa1c149aa805a822f00bc00c8093022e04643f280430eaa4c7a0c3c00b0e42010a0a3c00b0d92024c17680428233024c0304117812600c2001c0030c55024e00c88ef0126089c14f802e8127024c0cc40c989a2045a049c01911de00bc05b809300be00bc00c82ed00af015c00640b7844e0472049c0930fae1f94004409385da002c05b8a4d003200bc04984b3019225bc69440c991de15ac50a8d991911024e017801911de15ac2d08b711c0a355404992b9023211240178019019215ac2d08b771aee2dd46ae80b7109e003443f8e330ca618147038c5100de33840d2918d04261d140e889828233051c8c840c9818e072205bc02f0032134408b80c9016e1f5c00640c991de15ac69b8b771aee04645b88d550f3a2dcc7bf8227020224c41e28871071e339c1e980c8822f2224224400187ee045c453850b00020014a8740b7803200bc477856b1a6e2ddc6bb8b711aaa360470284d11dd2024c95c8a1312ea02da08cc25f1331045e1fc83f70666229cae540b7803223bc017856b0892194c43e882115022cac19983f907e6051c285839c805f00bc8898042814b3ab4570402f82f20bb40174093829a4842034c00510cd00be09f800b14aa024c04b909b0032025c113805511de15ac00580090fca054c49a902d242e389c6208c3512e225d45818a911aaa0a54a79812d1426073c4ed8333162631a200cc00b021601a400c802f22260a6c05b80d118e6029408880cf0246061c8318eef264e3b82052c00b0032042c0349113053602dc63980d1005e1f4c063880917f62fbc6cb8d55030e0464052841b11be326c50989c91a6e504a052c10b22260a6c63980d10232104c07a80a5022e33548d282b51dde1cc46d9411981ea31cc0688dfd08be096415740a598e603440859263014a3544087841324ee046205bc00b030e02dc0d084f9033d068600c8187016e00c400580692226157401787d30eaa20245fd8d970b3a12cc0cfc111021609c205bc00b021601a400c91130aba00bc3e981b517f62fbc6cb8d55016e292c2ce84b31fe6237c64d8a1512de343205bc02f00d206d45fd8d970032444c2ae8d36814b042c05280b7074639f42958c0b1dfd014607d91fc805f018400cc0690216002c0cf8187005e0a7407a80190cba171c04c80a9019e418c09e8f5f04ee376200cc19f001600bc14e818700d2019c028809902ae02649f8887310fe05fc00c856c8133310461f8d971ad602620bfc0c7044e202428c8bfb11c240ba028c0f501a2042c08880cf20c604f40288f5f07563762017c19f044e00bc3ee818702f3002c29c40f18016396c1bb402f80d21f5c0cf8227005e15740788179018e45c2078c7d700ce1d54352402f80d21f5c0c3819f044e002c02a817f00ce03c47e28809149e2fec5fa888915ca35dc756851b125e237c47088e7034201ac08791312c0602d42918331200a339c5618ce1039e08540178714834303c4069810b011204f419c91171e363f720cfc1870333002c364418785da01a2099c4d91561025e005853680d301a40214039820200e42af80971c0d028e6b3865c812f2f2c1c98b4a811b002c50a8a130a16028a034c00b012e01a4004865d1882365c046859e8147192c0518b09103a229c1e283c1024b03fc18340a392ea396c637879113b501d61a3812480d3010c00580750a7a01a203ac133001600244768187149a017c04b808d0fca167c21e8b711aaa14f450a8a130d9225bc05184b3096e130c6c7873b00e9061e005853d030d063e72d8b4b18aa01bc9c6898280eb21cc43f8075130631345a289d716c101d6439887f11da1f94029810b0bda074c06e85010482275c7ea8291229201ac57f8e931d5a170c313814f00e903760e985ed00a6192c5a58e0700de0c4c3468bc115ca2c0c10a8269052102b62f6874503a62d4a051c7e511da16745b88b7516ee38147258d551aba39fc6bb8a1514261f944768053015a24bc0c780dd0bde028a06ec22d04be23b43f280530c0a2d840378c4d2c1a260c5e5845108aa03720c7d38d12f601bc30240ad8fca23b443f8873015a58340d6814f031e463410d81d313a9063e3888619074e1a320c3c00b021602a48744133801614f400586c9001a00240058069012e023409981990b3904ce3f288ed11122dc45bb8d55017e35dc7748a13125e097c1168e070f2204862af8be6823f06f40c540f39d02062409040dd89b2090c3f2805300de53cc148814f28fe)) (q (ReplayFast.packedGroup 6 0x56c5268f49208e1b9c5e583d320c60704046403b9cfe17b434a868d068e02fc0478083007502fe2f68e7f00ee165c3144049911a24dc61c8e7f186a392c6208b23099a3e2c045807d06d60bcc17a82f1271a0ca432586930d1a2c5402485ef066901d604b8001001e010c01188ed001a223449b8c411b2e523402f4019812e008c0078001001615743f280bf0186017c0be807511e623e401880f1028e2dcc5b88b791aaa35ac1b08f6b065e1d245e58c6d188e314c673826b26522544228801880eb039405f80230fca025c2ae81190242051c5b88b791c9635546b5807514260d847b587490dc22b9c8be8119004602fc0a38b791ad60d840908f6b0e921b8456c80970aba2dc46aa8e591c0a030c3f282310522053c8cd41479c1a025a090c0c3017e008c007817d0061046606180bf0046003c04b817d0aba00c4078cd9b15e5039617680be818702fc01180970aba00042668dad036902fe0218097001e02fc02f80230aba028a03cc50100f102fe021809700021334011855d11da55dc446800c812f002c226800b001e293c04b819100020a740118055003a089c32e800d186e310461c808b111a3dfc5918e7f271a2e0414b807d0a7202e6080903907a62d3204bc023012e02e417680d48173025c005800f149e0bb40b640978046002c007809902a615ac47f80d50fca015404b9217001a014c0218023020200040a9856b11fe1f940078227111a569c8168e27186e30e418f83231efe39fc55e818e81330364808802f820a293c6724023801e00bc004800b0046024e091816705da418c886808d04ea5532011c0230126156c007802f00be0024033800100161f5c04c88f511f602e45b98b7116f235546b58f6b0e7a1d241b08be7169e36345a3832f1c0e31a46218c4d04d6221c17a9329163a254400cc0191a7902e60498d730045026600487d70046024c2ad8001001e00bc02f8067001635cc5b88b790a1e0d846c08d551ad628545098f6b0e7a2f2c6368c53232a0fcc1c5919681270004011800f005e017c033806100b2359c01180090016003c017855d05da3652017c093005e0182040c4cd0b422de46b580b8805f002411380010046133406380990af219e449a933302fe282c3604025871e093c1e2402380161134004400f8002003c267802f0046156c07887d311fe00943aa888f010225d44b88973018603944db859b16e62dc45ba8f7f1b02392c1da8b410a1e0d8405f8be70762253404185bd02963742061c0c303310096012803081e3009403040bf801e000401184cf001603c4ad0838b04d656da012c00f0046156c00084cf111655f2011c0bf005e002c01180e9004a030c8318061022f0cf406440e59b563182064c12301a23bbc993804d1dc2033a012c02f001e4b4c03080238002008c00784cf018618d46968c411b2e166c005802f0046030c3648001111e003c26787550c6a34b461c8a31136a25d46138c41164615443688b1716960bc41d8836700ee4df2011c031017e0344017800f0002002c44580c301ea009483180a70c6a24e46208c351872365c7258a3100ce008c39d939d268a08cc11c81bf18e6474c27e872d069e127c6794023805e1f4c28788ed0002222c00784cf199226d44b8897306c22d1c5c5859b28ee008c4a685be804b00bc000800f004a5232061c2ed005d02fe017800f0aba000405f87d7099e00c43aa8f54817f00bc007855d00021b5469d408d846603340a24023801e008c5c986e109b2023440d9476811b3124000800f099e002c370895509b226bc4b8947680b70e541a688aa805f00bc021405784d60bd4671833116c900be017800880a3089c6de402f801e000444584cf120a38da016c1a712a9006622989da801f002c29c82ed0086002c29c8097044e000402a800d0eb634b4000888b00aa30e451884d3136e30a404b8227020230dc7bf8abd00160f4c2af93152b410006005802f001e015c07a8001022213e437f4001801600bc000806100861f4c08480510032031c98f400f8032002c0008109005e01442ad802d00ae1b2403088ff0fa6016c0889063006202342cd8b7316e23dfc6c08e4b1aaa02fc486919f138a143c368897506c22c5c63680c313b62074310800f2309030e47f8118811b044407a84b3018608e40de920302ba1c940ca82730229016e26880c71ec5015e176802d8086000601780190016016c016805700020bb407a84a7022213e483182390b8e1e02000c019001600bc016805700b60004072865c8003002c364802d005e002c006801900ae156c02d88ef00021f643ef859f16ee35dc046812080030064005802f005a015c2ad805b11de167c5178b7116ee21cc43f8d811aaa35dc4e28653011a20846358c511502032422a850b022e0002064c8ef0ab628544e2800b0192276c22886df1305032602f855b11de002c4e28a1501922dc45bb8d811c9635dc7198653126e023412f887318d6192c5fc8133092e2c9434983f302960e72064c8ef0ab628544e2800b0b423e144e9864b18de3154099808d186a392c2b3868c811b194cae24057827e05aa016c05b003223bc02b8227126a30dc6208c3518723dfc5488d971c96355473f81470ab600b43e980990d423ba4287897512e603244448755033a166c1b084c503262d1c0468e771622045a064c6a112e6) (q (ReplayFast.packedGroup 6 0x136088804d09da550202ed271000d016e2e18bca80af13cc2e191c50c861a42026c00100ae342402d80f9015e0c346a8804d07c60df202dc0011a1202240c483390f91015e0008d09021e04d41d18d510825013620683da8077089c838402f805e010c005c00702ca002a017c043004e001c095802f006600342f28c37188230e47bf8d971cfe28c40ce925f057200ec2cd84b309a20444ac1403b800200242a5854d00720444065403991121d6c28d86890b1a240a019c001000e04ac3fa815b0b1e034400682b5111218ec61b8c4118723dfc15c8d97146200cc12b84d10eb6043c2cd858d136a1754249867f16cd00be0958027000e00340048889125e310461a8c391b2e392c73f8a31005e0ae401c84d10eb6166c2c686890a36497c2a6864b1cb637440a583470d261a4438b803680730004107402f8002056c3fa858f01a203cc15a84d10eb626d44b78a331a92245c29089e6804f006c02140238002105451683a113cd006e003801b001a04ac44780ba8037010c00680070036002200ed5410a89006e0958889125e30e473f8c351c9631046cb8dbd03be3dd454e8037000722243a185ed0b86000cadf4011823605540888185023e062c0b195ae801704ac7124007800201540828a49000e002c0048099003600640458011020e03844468227126630dc6208c391efe2c8c73f8b8100fa007414b938d0fea008a00ec0550116054c06a810100422af405c401180024304017400b8002001c524810500aa002c00e87f50022233c007804300120034045888d126630dc6208c391efe2c8c73f8b81052e4e3403e802381720d4a005c0090016036415c80d480170004003810505721bba003c0070a7200040828a4900161fd400780070032010c02a800d0116223c00484d30046041c08082271d923104591904917024452011c0010b021fd452481051ab6404c29384a12981002e082800700320024021800d00aa022c3ad888909a614e429b90130202089c6c884851266412c61b8c4118722bc47bf8ae51cfe0f141e98b9900150066000813f2129002e77a8038800f00040048a49020a015400587f50b020314021800d025622244978c37188230e45918e7f1462146c3448027001e0044269808b268626d467a938d1dea2e047c5896f130a35246268b0713922d1c5b0800700b60c22008c0010b021fd4524810500aa063427384db0a2a145c7d18138801f00042c0817501a20adc23884a11971002e02180010012292402a812b001a1d6c444892f187239fc51886890572035416884d301163bd457784851ab246e419a8a8118a9000600580010046025c00c803b0fa6013400788ff11da03a404080c320c6045a007c04d004600ec3e980010016026c061853f011e0044000800f0046025c01d87d3009a002c04d80c3010214fc047805700be030472c808301d612d4260805d10ba17bc4bd80a316762cfc1da8e7f177e0da4314868d05e6148c32140a390ba17bc1f9958b26262c8417e86b90c510176000800f0046025c01d87d3009a002c04d80c3010214fc047805700be030472c808301d612d405180751bde0172051c04d004600ec3e98001012e003c040805f0136030c005853f011e015c0608a131cb212d42608983189a314c5a289d9020501762f680750d1a2e5c103850700b9020e25a84c10102017c443887b01062ce459f8f7f177e028c28781510b79030607584b5098232046448f7f16462a445a080832b160d440608323017d03061c5838f071a420c1358608817f0f041df824f04d619b46734083910e21ec1ac915507e5015e061800b001e000404b803b00461f4c02680810a7e023c04d805f017e2dcc5b88b751b2e3dfc6c08e4b1aaa0ed473f8e591682020c05180c900ae21741f983f906ce0e2c06092a480af260c6268c530cda009402b8b60819317b439e868d0b2e1892051c88710f6143c1b091050bda1a3405185070cb5020e011804d000202fc5b88d810186002c007809700761f4c040853f011e2d046aa8e5916ea0ed404d805f127e125c4be814b07e60e3c041854906cd020e443808319ce30b41b240c385da00ea05fc097009a166a047c001012e00ec01187d3009a0204005801920c6023c0748c730191020e43d8887063e01dc041861d01462f04548893f07e6052c8b340a38d2a1a340a583131d3d026e018808f801e000404b803b00461f4c02680810146017a03ac5ed0e7a18aa026c03b011e0bb400c8123012e05c42a5803b0046003c0059063009a3bbc9938074811f025c011803b0fa60124000407995ae06cc2584075976e08e2024c0c7253500ee00c800f0016293401d87c51e9201240118001012e010c476800d111a24dc6208d9722ed012601d87c50032056c007800b075e01d4011803b0fbe1f640008097008623b4006888d126e30e473f84cd1f16022c03e82f1013500ee0008097001600640078043004623b4006888d126e30d46aa8e4b1882365c526803b142a284c4b791770efe01240478c6d18a602fc03c8132817f1a342f7874d13050126011804311da0004006888d126e30d46aa803b142a30e473f8e4b0bda1c444bd868d28f256fc1a3831305fa0cc474f403b8002025c0058019001e010c01188ed001a223449b8c39186a392c6208d970ab6155c2a88075009200ec951808f8efe) (ReplayFast.packedGroup 6 0x40461b8f7f0cb60f4c55e8c351c96365c578877f02d2206485186e712b236142598b190b3214042aa81831696053c02d403b800e002c266803b0002012c003800b013a000c52080570eca28a45118a270bb6011202bc0010096001c005809d0006290402980451a4a127403684fb143e01ea022c0010089014e00187648097001c005809d0006012c69280010eca290402990a312b23ed46c3405380021d94520806d13be014c0008a331b0e255c4ad89591052117c372886509421ce2029c0011a29012e00180010eca0116295822e8017000c005803f8eca00040ad815e8067043c09a8f2c803f000448b943a8017010c001800b0042007c00440218002055452084f9007d007e00580070066156400f800302aa00340108153044e16645b98b7116ea2ddc7bf8d811c9635746bb819d025a13cc499914910e621fc21d806f03562082010c001001605540018a410966008401fc77f02221a72010c01f000e00cc0068559098612dc01f8f7f02a6089c0ce802107160c5c1e283c1167e360407f8bbf186a24cc439887f060e2c145aa84170be2044a010c2270ab2130c25b803f1efe06740a989d30c962d2c584806f008a43cc7648021186a30e47258e7f09e601f43704045844e207412d8125004900fe0a98227167230dc18b812d1e4624ca00fc0330016001c2ac801f0d91002e0058007044e0474019400b8002001c0198559000600fc005877b2049002e0018033000e0024005805f0ab2054c022825f045a012c22a859916e2014c72580568097011402f81530ab216645b88b751c0a36047258d5d07ee0fe427985c30096015e2f785070d21012e116825f0c0a02445b08bcb08a22c443a88069066501160a9805f0ab2011422a8453048216645b88b7516ee38146c08e4b1aba35dc14683f709e6170c49981cf063621cc8c6833e808b156402295751d91011602f85590b3221fc0a98b7116ea36047258d5d07ee13cc2e1831b00d24634022855f00ad01160a9811307321874850400b8012001c001805f096e130c019800b04be08b4025864b21e60112025c153096e156412080530bde141c3488bc117762c0c5488e7f27160a341fc8cfd0fc21f6c02540538002054c6738e0718a226040298bc117762c0c013855f03d64e2a029cce70abe1902025c1cf040a06dc683404582a6017c2ac89d3104217bc1e9855f0a0e545c029400b8066054c003800300be12dc2ac800b1d92310461a8c3916062a447258e7f07f213cc2e1855f00a61b841208cfd15020a340e78205036e012a005c0010066001c001805f0ab200fc038887f10e615641e9855f001500fe00f8006806700040018a41006600fc02240878eca20648518959191d00fe01f8003006600e401d8006810304041e285030792207417f8631185617d4a2a403f8002000c01984b3001a02ac00384c3096e00fa029c4b70986274c5a586e10fc24e34029806e80e314043b28fe6801712dc26189d30dc21d14005403f8002000c01980390202001c1138935186e310461a8c391efe365c72583c50b3e1934281854b185631540388b2707a6157c37080270fc2260437b881f073d00e6a51801b0216021c08783868067001c31d8c411b2e168c00082b90012003401980031482001c259826517be000431d8c391cfe30d47258c411b2e30dc7bf812b0c9a43b41a08c550a9e2d2c01b80270fc2260437b887300de4e32019c00102160ae40aa8085021e04d41d1853b1c46342401f40278fc202b200dc001061a0c3c18580f919f22fb2005c7e101b9000e021800d0006223c04040038002002c51d800d0006001c084810b028622241138933186e310461c8f7f1b2e39fc518801b02b61fd401386d300121cec1d684d10a361a2466589b512de067492f859b14fe37442a5854d0c963524519846b129a277c1ee83c110961b12013c00100361fd40ad80030212050c113800d111224cc61c8e7f1882365c5488c371efe001c085800b147604046de918b24be40e4a858009016252a41e9854b24b21184369873b0abe064a005c04300160ae40138007001a000c084810b028604ac4448931186e310461c8f7f1b2e39fc518819d0066044427495828067000492f888909a21d6c28d859b0b1a153472d864b169631546e8806f08de46e200dc0070006042408580b70285000e0008007000628ec522812b001a22244978c411b2e2e6c000800d0036056c0018a451476001c0198097001200e4088808f02ba204c0f68176811f000408887f5032a045440981ec80732224095892f187228c473f8c411b2e30dc7bf84d1011e067492f859b0a9a00e2047c4d1111204ac4978c39146239fc6208d970236497c2cd854d007202d4087808f0111025e0008003057228ea019c0010006291451d801b0fea056c2c780d100660ad415c811b04ae043c0cd401b8002000c51d801b148900be000811b011201ac0a2836b07460c742ee84128007010c003802f00060034aea80011075023e059816102ba02bc7ff4083800203442c7810f033604f408d833923be104c48b83b28007010c001888b010302f400340038086003400180070ab222242b84003801a00bc00380032baa017668884e1033d000e003800d111224dc6208d972416126c61c8e7f186a392c02e859f1eea153c54e8e5b07a6157c00480030dc1)))) (q (q (ReplayFast.packedGroup 6 0x30dc6208d4f044a365c2cd8009003b238c328802c80230004003800500aa003c113816900060024471800d1112179461b8c411872353c6cb8a3100224d0c2cd854f005a009c32887432bee0dbca4d4011800201542f28c371a9e238c11384b3098a12e400885010c96396cafc865080230444085801d00a9003e005800500224004007401180160014010800d111a000c00488e911c60154003822700b230dc6208c391efe365c008859b0a9e00bc98a82f5066203bc1e08b63073e253c5938c2a805f153c7038c2b05e2178c1e0801381de556a008c007044e001402a800b0042003402c8c371efe196c61c8e7f186a392c6208b23111a002400188e911c612d40758011262a0bd419880ef06d22b8c314401181d6015425a84c10cb6339c7038bdb0c9600440a785f128f218a4375875f0fc2165c34740118cda33841c883c48017003400280550016001c11380030bca30dc6208f7f19e2365c2cf8f7500120204328400b801a000400580050efe290400380550202089c0b4800311be223415c800911c623a400784b309e22c642728d0913c228b44c38513222202c4094841d063a0d2c01c803d00c62bc47bf82330cb60f140d1801304dd003e00080050155002e000800509f20ae40554007800e1b24002805f00aa05040038011099e05a400688890012000c31e8c41164600bc07c8135001e1cec005400f837a05a4a4f400b8c7a30e45188c411b2e133c013859a800f000c002800911d2238c02f800d1112015400384cf0016003c12f86051c0e00d45ba83b51cfe28c401b87430e9e043201bcb55188651e44db8cc108a211acae68366806b126c61585a0801f34b46208d9700aa2e6c02f400b9736359431e4007828200140b482b9009900160008003000a056c3fa80071492008c00740078006008c00080050fea056c00188df0b1e034415a803f09a2002c006825911121d6c01a85e5187239fc51889b512de21545198a351476279c67a8895116a0dbc87f8e83000e022c085403580021fd4068815b0b1e0adc00188df0282106c2558e228017001401f800b044e00d2005c001000a1fd40ad858f01a20ad400188df0012050482292f51d050016000800311be002c0aa80051492008c000857f01b216e429a8aef0a4a127c2519566804723c40044005801a00140288005001a002400188e9004618146de4023800a134401186ca805b00042a78c6b18562524afa40238016046c002800d0eb62224004800311d2238c26881551aba39fc51886890a3626d46708149005a008c11e82490d9209fc9a18cf50346330c10b402d801a000c364802799ea163407340238b3a2dc4702828d0526074c3ed8685065e1892005c001000a000c46f800b004e041452481ef0afe03642dc847109fe117424f84a320fe035c51688b50766008c29b402780060014005800911d2238c47884d3111652345b98b7116ea2ddc5788e051aba0ed46bb867901be24e432880271856069c2b2826f07a6157c1418bcb0e8e085a013c4d3004e00b467091930abe24aa016c07f034a0dac95595cc804f134c0a78073039e06a45cc81eb0529002e0048001000a000c46f88f10216002c0138a490afe063427384db0a2e385c289876f10d641fa013c101044e238c47884d10b4636f41e98b7316e22dd45bb8f7f19e238146ae8d77079255bc06f8041170a2cac2af8bcb03a61f845cc804f002e1a0c30b400b8002000c478800b020a29248a2400b800623c415c800b0152006c6a8817a801700143ad88890572134400188e90016097c30286510b4631145b98b7515e2357473f8a31231a1a246658ce101da08fc2af802d04dd002e6de80058002000c5208005001223c4006816d0016009c014d2c900b1009e000800b14820014001800911e205b400686c9025647aa005c00114820014001800911e205b400688e911c6055446f803b010e00042a3836f0016055c6208c391b2e19348768c55006e2604013400b8002089c0058d4f10fe43cc41091c518d631146288be70c9a1d140e987e116e22dd45a88d5d13021154014872e807700040858085021e04d429d8202800b0014004403996362dcc1b3859905ea0bc42a78eb6800b003401c82b9000623c404c84cd11d2238c44683d300761334446808b009623a447188f1000a33c402286051ac22f2a022c4cd0116012c029804516ea2e7c2cc8ae51646153c2aa805720122f2a02bcce71ea62d2a01dc3d30116012c07e80ed04da2f0c1098ae1163e3ab41b6938d0075014e04583b51cfe0db49c6804501da00ea002c08b099a2c6c5b98b9706d60db42cc938d007615545e5800506e9012eb0680a500f900ee197885b184900e600482b9000623c447188e9013200e401d800c808b4e34197809e8077089c0058f7f19e200ec49c8c411b2e167c3268081104100ee0008101044e002c7bf83c50abe0f4c43f90f3104247146288be7165619343a281d30fc22dc47028b51009e26040a484552ab5002e5b98c370c9a24e443f8820800f4e3409840038002000c003815b00a6057a003c04300120004001803b0efe05a4520800b012a000c01d805f044e001c49a8c411b2e002c2d184b30002000c3bf816900be290400388190fda428c19681c1224e04bc975400b8002001c00580030076017c1138a410572003444689331882) (ReplayFast.packedGroup 6 0x418c00b800f0465007e0018005055603dc831910d011a003c00bc005038203dc831808c801f001400081bd26ae0574ad140058026005c00f86b5000600041b0850f000a00340108017099a003c06382271116055cabd95e91871007e00b8061003e0032010c00d002e008400f80668043000c00082ab146e003c00b87fd0016243c8fa9246803f00a400240178006007c00b92d10f8e1f342878031000a13342d18b75076a002c045888f07de357a00fc0030002005c005800f147e0aac8fa80250002000c006800f001603d400b8a3f055647d400f8021000a022c1b0850f099a031c2d195bb15e62dd458086e11aba0ed41b28ad904360c8418f81e2804b567c012925912b64ee2012c001147e28cca698d888043001404584cd17e22fec5fa8f7f15ca2c8c6cb8ead0b3249742a6802105e20a5c1b2887b06420f7c05f402180060014045800b099a003c03c8b4a803f0004007858f01a224440748e83083634048d28eef09560aba00bc003000a031ca468b7716f235dc6b590df0cf205643028da4802b03a494a40058006003c00280fb002d00160008003003e0014268800f018e0084005806125a2168c5ba8b771aba28c46bb86d70a1e06cc5f583610fd21c6c38c8715042e26c400a85528043000c000801f000a134400780c70042003496885a30f8e1f345b98b7516f2002c7bf8d5d146235ac018828b0556143c6238c530dc22b645668d11090a4e149b8846d1982338c07f81ba80471a54310905a8043000c2d18b7716f235dc6b5828b0dad007e0018005001e007c96840058046019c0008025004600ac005800f0ffa001c79e800523922ddc6bb802102ad001600080030046003c3fe8005004a00ac0038f3d0016089c28783610042055c78c8c4117d2365c38d87170b46167c2a680268043000451b8020804f000c25b800b044e031c0138dd5169630dc6208c3915863dfc5728e7f033a01bc24c402b8002042402340258046002c01240278ca612dc4e9802b0c9500960008143001e059c3fe80f5023602249b980328047009c3e28025000a00b40058007000204240078a3f053647d492c80231a922784666402d8006031c11388f1126a310461f8d971ad6168c8e4859f02b212dc9e14027800600040638005004a009c005880917f6365c2d184b3000e47d401140278006089c7e540258006009c1558024804f003c005800301ea046c2e380a92bd6065a012c0012532138c4c58022800b000c0078005003f1f141768001021603442c780f5056a095c12c8082800b0004001810b001e03442c780c7004a1ff44908e830712001400f80270002011a013c003044e3e04404401f8002042c068858f01c6040407a80da800b0004490810b01a2163c00f8837000a1002012c0010006009400c800700c9009600092848033171c001400f801e0184001800f222600643ea92d08033003c030800f003200c200ec59916e63dfc0ce865b1ba10066001801902a61f540079113004e133400685590116143c1b0801d005e2f2c016859916e62dd47bf83b5004a08aa016c88710f600b2017c003001e444c01384cd0032156406381d3218a2b7c10d402d80060d842878bcb17ce339c31088f717822a4491240278002000c00782ab05da47d424780238002042451f9443137d007600183610a1e054c0079113001a03bc07f820717861c1457f8e930d1e17c421240198002003c51f8001001e24440748940802f0aac00c400f801e004e2f38002801f003c2688db70006004c0078889036a019a007c00f259a000c00780230f96004c44080c70a1e005cae880a0802f000c000800f00461f1400e800705da005a011c049000500761408002801f000400180230fa21f2c009800d044e031c007800705da007409d95d10cc220cc49a85590a1e35cc5b98b711efe3814006819d07920f0407f83e91bba5402011c0030002004c0068227018e003c00382ed003a456c09d401d80061f5428c88f1091e042c05482708027000c0068227018e055cabd8c410a1e0d843e88d970045003e0078bfb1b2e35cc0018013000e0bb400e40238c9a1b8200ec001146e00743fb86e512b2008629691f523ad003e001887310fe004c003800d05da089c06388090a1e0d843e287d117ce2c54703801d0ab2194c007838f18822a446cb812d07e643b40a68332803b000400bc9211bd9004e001800d044e031c3ea81b507fa55ea008c0031116156476d8f552aee143c1b0825f0fa256d2007c00311ca23ac404850f06c21f445e58be70c8e45245c789392b7a32aa006c0070d92002e1768002800f0aac00140058286043c09a8faa8007010c00180230002001c002800311be163c00582190572002e0008005000e1fd40b4858f01a20ad436391d304ae09643b9814508e24da2003c0030046001a004c36b06ce005c1844007800a015400382270016003c008800d1112179461b8c4118723dfc5918d9700ba133c00482f506620fd45b18077129a34442cd9315090a153c07786088013003c00280550006001c0058011001a017426785e51882365c61b8f7f001223a447182270ca2166c2a78c2b05e20f0400983c88023001402a800f000e089c0018011099e00840048b8d186e31046a78d970b36153c2aa801d0386049c46a4021801e00440028055099e001c11380030bca)) (q (ReplayFast.packedGroup 5 0x11ac1b64009800e002c00d8009006e00e4007805d056e34cc01e40098056004c01280230056001402a86e1005200645bb8d770011006602880651cb6007c00c40298016006c08d8056802700d4009401b801600b2002cbf51aee0014004c5e5002d00165fa8d7717f6006c4458679127224dc116806110b200746cb8b2300ca001458480088037050401f8029005e006c7b9805e806b2fec00acd97008d004e03186d71882365c02440118022004a002c0350025000e0018005002a024a000c005000207fa032c49b0025018e35f800280c3000400a90fe80bf00045f6405d800a418a02dc005000254fa02bc01503010156a9d800280a73b6c0094051a416004a027c00502e501360009384809700148864049a3a2004a023cd730025011600a80010fed010e0008a36808300046f6403f80020054490403d800a343a01dc00509f100e600080150ff900de00a8166806700140a24031800a029a017c005022100b600280f6805700540304029802a034a013c75500050096287800280470d8400140218aaa004a00fc54f0025007626780128033167c009401780ce005600b8031003a000c1b0850f002a0064447800d0eaa093c13585a9238a18945cf8d9700410076009800306c2143c00e80150032223c267800d0eaa007c5b98b751efe39fc518865b033a51e44da8dd117ce17b44bb89790c4a049c782401f802a008400c401d80060004002800b01ee005c074801d0b1e034400782ab019a418c0a28eef04ee033a00ec0030026005400c84cf0eaa1f547bc40198026000c00c80150eaa002c15580250faa456a00cc0030026001400080171222042400582ab004a0a6c6848d111bfa37d40b78d1d02ed0056005801f002e00c40018013002a00343ea80070046054c287836100523dfc0158b7116ea2ddc7028d811c9639fc38293f9004e00642f685c303b61a3c47e8507040e3c1200cc003002615640a987d5001a002c5f38ddd003237a4135801c804f004c0028003004600542ac8153001a03ac25a84c1004e40a41c5807506b20fc2015c0131ae60052014c01316e635ca013c0031d5a3a4c011801502a61f54006864b1cb60064624826b110e0bd40fe86ed12a2198a011c001000a005c65340158002005c00a40219736004a00cc621277a008a00bc0050006006405382ab05da005c0018013001a089c1b0850f00421f5401486bf17962fec5fa873f1b2e35dc01385188053004c01080df1882365c905849b0c462d2a013d56f079d005e3b58016804b001400780cd028a03dc83181871a1d003e00281c1001d0086001800b00320aac00280010f0204da00bc00501ee) (q (ReplayFast.packedGroup 2 0x4600a8c408013000c0048005003600ec02d400f8056089c0064001800a001c005804500960002004c005000e010a001c005000e000a002c0070016002401980050072095c0274005801600240178031111e009c00e806b0056004431a800500a634b403180550042007c6208c3918a62d2c5918a31009a) (ReplayFast.packedGroup 1 0xac00780030012000446f803f002224d2000c007000a002c0008041001a000c015801700b2))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok700597 : (runProg 6 (evenMask 217) (s700597,get4 s700597 0) p700597).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.pinC 24 0 (by decide))
  have Z1255 := (m.pinC 24 1 (by decide))
  have Z1256 := (m.upC 24 0 [25, 26] (by decide))
  have Z1257 := (m.upC 24 0 [25, 28] (by decide))
  have Z1261 := (m.upC 24 0 [26, 28] (by decide))
  have Z1271 := (m.lowC 24 0 [25, 26, 28, 16, 8, 56] (by decide))
  have Z1272 := (m.upC 24 1 [25, 26] (by decide))
  have Z1273 := (m.upC 24 1 [25, 28] (by decide))
  have Z1277 := (m.upC 24 1 [26, 28] (by decide))
  have Z1287 := (m.lowC 24 1 [25, 26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1380 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1460 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2085 := (m.upC 40 0 [41, 42] (by decide))
  have Z2086 := (m.upC 40 0 [41, 44] (by decide))
  have Z2090 := (m.upC 40 0 [42, 44] (by decide))
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2101 := (m.upC 40 1 [41, 42] (by decide))
  have Z2116 := (m.lowC 40 1 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2120 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2123 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2127 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2146 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2182 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2208 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.filledC 7 (by decide))
  have Z3894 := (m.forcedC 8 0 (by decide))
  have Z3895 := (m.forcedC 8 1 (by decide))
  have Z3896 := (m.filledC 11 (by decide))
  have Z3897 := (m.filledC 13 (by decide))
  have Z3898 := (m.filledC 14 (by decide))
  have Z3899 := (m.forcedC 16 0 (by decide))
  have Z3900 := (m.forcedC 16 1 (by decide))
  have Z3901 := (m.filledC 19 (by decide))
  have Z3902 := (m.filledC 21 (by decide))
  have Z3903 := (m.filledC 22 (by decide))
  have Z3904 := (m.filledC 31 (by decide))
  have Z3905 := (m.forcedC 32 0 (by decide))
  have Z3906 := (m.forcedC 32 1 (by decide))
  have Z3907 := (m.filledC 35 (by decide))
  have Z3908 := (m.filledC 37 (by decide))
  have Z3909 := (m.filledC 38 (by decide))
  have Z3910 := (m.filledC 47 (by decide))
  have Z3911 := (m.filledC 55 (by decide))
  have Z3912 := (m.forcedC 56 0 (by decide))
  have Z3913 := (m.forcedC 56 1 (by decide))
  have Z3914 := (m.filledC 59 (by decide))
  have Z3915 := (m.filledC 61 (by decide))
  have Z3916 := (m.filledC 62 (by decide))
  intro h16 h24 h40 h46 h64 h94 h104 h109 h116 h118
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := Z1254
  have u89 := Z1255
  have u30 := (R u94 Z1500 94)
  have u41 := Z2083
  have u105 := Z2084
  have u110 := (R u46 Z2329 46)
  have u49 := Z2488
  have u113 := Z2489
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s700597 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z2430 u109 109),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z568,Z3224,Z568,Z568⟩,⟨Z1179,Z3769,Z1179,Z1179⟩,(R Z1789 u33 33)⟩,⟨⟨Z156,Z2641,Z156,Z156⟩,⟨Z724,Z3328,Z724,Z724⟩,⟨(R u89 Z1323 89),Z3882,(R u89 Z1323 89),(R u89 Z1323 89)⟩,Z1992⟩,⟨⟨Z267,Z2813,Z267,Z267⟩,⟨Z902,Z3465,Z902,Z902⟩,Z1447,(R u105 Z2147 105)⟩,⟨⟨Z353,(R Z3021 u57 57),Z353,Z353⟩,⟨(R Z1038 u116 116),Z3633,(R Z1038 u116 116),(R Z1038 u116 116)⟩,Z1589,Z2269⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z594,Z3251,Z594,Z594⟩,⟨Z1229,Z3799,Z1229,Z1229⟩,Z1834⟩,⟨⟨Z182,(R u49 Z2693 49),Z182,Z182⟩,⟨Z762,Z3359,Z762,Z762⟩,⟨(R u89 Z1370 89),Z3910,(R u89 Z1370 89),(R u89 Z1370 89)⟩,(R u104 Z2010 104)⟩,⟨⟨Z290,Z2833,Z290,Z290⟩,⟨Z942,Z3514,Z942,Z942⟩,(R u89 Z1492 89),(R u41 Z2186 41)⟩,⟨⟨Z400,Z3052,Z400,Z400⟩,⟨Z1070,Z3663,Z1070,Z1070⟩,(R (R (R Z1631 u16 16) u24 24) u64 64),(R u46 Z2332 46)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2548,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z621,Z3296,Z621,Z621⟩,⟨Z1245,Z3832,Z1245,Z1245⟩,Z1875⟩,⟨⟨(R u1 Z206 1),Z2742,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z807,Z3399,Z807,Z807⟩,Z1405,(R u104 Z2068 104)⟩,⟨⟨Z308,(R (R Z2888 u116 116) u118 118),Z308,Z308⟩,⟨Z972,Z3543,Z972,Z972⟩,(R u94 Z1546 94),Z2230⟩,⟨⟨Z498,Z3101,Z498,Z498⟩,⟨(R (R Z1117 u24 24) u30 30),Z3688,(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,Z1725,(R u46 Z2352 46)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2600,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z669 u73 73) u109 109),Z3312,(R (R Z669 u73 73) u109 109),(R (R Z669 u73 73) u109 109)⟩,⟨Z1288,Z3864,Z1288,Z1288⟩,(R u46 Z1933 46)⟩,⟨⟨Z244,Z2789,Z244,Z244⟩,⟨Z823,Z3436,Z823,Z823⟩,Z1428,(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨Z331,Z2989,Z331,Z331⟩,⟨Z1005,Z3589,Z1005,Z1005⟩,Z1568,Z2247⟩,⟨⟨(R Z536 u9 9),Z3135,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1160,Z3745,Z1160,Z1160⟩,Z1757,Z2400⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z2460 u16 16) u40 40) u64 64),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z575,Z3230,Z575,Z575⟩,⟨Z1187,Z3776,Z1187,Z1187⟩,Z1799⟩,⟨⟨Z160,Z2645,Z160,Z160⟩,⟨Z743,Z3333,Z743,Z743⟩,⟨(R u25 Z1343 25),Z3886,(R u25 Z1343 25),(R u25 Z1343 25)⟩,Z1996⟩,⟨⟨Z275,Z2818,Z275,Z275⟩,⟨(R Z908 u17 17),Z3493,(R Z908 u17 17),(R Z908 u17 17)⟩,(R u25 Z1464 25),(R Z2169 u110 110)⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3031,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1042,Z3642,Z1042,Z1042⟩,Z1596,Z2273⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z603,Z3257,Z603,Z603⟩,⟨Z1233,Z3806,Z1233,Z1233⟩,(R Z1841 u40 40)⟩,⟨⟨Z186,(R u49 Z2700 49),Z186,Z186⟩,⟨Z768,Z3372,Z768,Z768⟩,⟨(R u89 Z1380 89),Z3916,(R u89 Z1380 89),(R u89 Z1380 89)⟩,Z2029⟩,⟨⟨Z294,Z2838,Z294,Z294⟩,⟨Z946,Z3524,Z946,Z946⟩,(R u94 Z1534 94),(R u105 Z2199 105)⟩,⟨⟨Z472,Z3066,Z472,Z472⟩,⟨Z1078,Z3670,Z1078,Z1078⟩,(R u94 Z1636 94),(R u46 Z2339 46)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z2574 u116 116) u118 118),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z633,Z3300,Z633,Z633⟩,⟨Z1249,Z3849,Z1249,Z1249⟩,(R Z1897 u33 33)⟩,⟨⟨(R u1 Z213 1),Z2746,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z811,Z3417,Z811,Z811⟩,Z1409,(R u104 Z2072 104)⟩,⟨⟨Z315,Z2959,Z315,Z315⟩,⟨(R Z985 u81 81),Z3559,(R Z985 u81 81),(R Z985 u81 81)⟩,(R u94 Z1551 94),Z2234⟩,⟨⟨(R Z509 u73 73),Z3105,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R (R Z1121 u24 24) u30 30),Z3703,(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,Z1729,Z2385⟩⟩,⟨⟨⟨Z139,(R u113 Z2615 113),Z139,Z139⟩,⟨(R u46 Z678 46),Z3316,(R u46 Z678 46),(R u46 Z678 46)⟩,⟨(R u25 Z1296 25),Z3869,(R u25 Z1296 25),(R u25 Z1296 25)⟩,Z1943⟩,⟨⟨Z251,Z2793,Z251,Z251⟩,⟨Z827,Z3445,Z827,Z827⟩,Z1432,(R u46 (R u41 Z2118 41) 46)⟩,⟨⟨Z335,(R Z2995 u121 121),Z335,Z335⟩,⟨(R Z1012 u24 24),Z3610,(R Z1012 u24 24),(R Z1012 u24 24)⟩,Z1572,Z2257⟩,⟨⟨Z545,(R (R Z3157 u109 109) u121 121),Z545,Z545⟩,⟨Z1164,Z3753,Z1164,Z1164⟩,(R Z1763 u97 97),Z2408⟩⟩⟩,⟨⟨⟨⟨Z35,(R u104 Z2470 104),Z35,Z35⟩,⟨Z585,(R Z3234 u64 64),Z585,Z585⟩,⟨Z1193,Z3783,Z1193,Z1193⟩,(R Z1817 u97 97)⟩,⟨⟨Z172,Z2650,Z172,Z172⟩,⟨(R Z747 u16 16),Z3339,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u25 Z1353 25),Z3898,(R u25 Z1353 25),(R u25 Z1353 25)⟩,(R Z2000 u40 40)⟩,⟨⟨Z282,Z2822,Z282,Z282⟩,⟨Z923,Z3500,Z923,Z923⟩,(R u94 (R u89 Z1474 89) 94),(R u41 Z2173 41)⟩,⟨⟨(R u104 Z383 104),Z3035,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1050,Z3649,Z1050,Z1050⟩,Z1601,(R u46 (R u41 Z2282 41) 46)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u49 Z2525 49),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z612,Z3261,Z612,Z612⟩,⟨Z1237,Z3821,Z1237,Z1237⟩,(R u104 Z1849 104)⟩,⟨⟨Z192,(R u113 Z2720 113),Z192,Z192⟩,⟨Z772,Z3385,Z772,Z772⟩,Z1392,(R u104 Z2060 104)⟩,⟨⟨Z299,(R (R Z2862 u24 24) u64 64),Z299,Z299⟩,⟨(R Z957 u17 17),Z3531,(R Z957 u17 17),(R Z957 u17 17)⟩,(R u94 Z1538 94),(R u105 Z2209 105)⟩,⟨⟨Z479,(R Z3075 u64 64),Z479,Z479⟩,⟨(R Z1089 u81 81),Z3675,(R Z1089 u81 81),(R Z1089 u81 81)⟩,(R u94 Z1645 94),(R u46 Z2343 46)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u49 Z2578 49),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z641 u9 9),Z3304,(R Z641 u9 9),(R Z641 u9 9)⟩,⟨(R u25 Z1256 25),Z3855,(R u25 Z1256 25),(R u25 Z1256 25)⟩,Z1913⟩,⟨⟨(R u65 Z226 65),Z2750,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z815,Z3424,Z815,Z815⟩,Z1413,(R u104 Z2076 104)⟩,⟨⟨Z319,(R Z2969 u57 57),Z319,Z319⟩,⟨Z991,Z3568,Z991,Z991⟩,Z1557,Z2238⟩,⟨⟨Z518,Z3113,Z518,Z518⟩,⟨Z1127,Z3719,Z1127,Z1127⟩,(R Z1736 u33 33),Z2389⟩⟩,⟨⟨⟨Z148,Z2633,Z148,Z148⟩,⟨Z699,Z3320,Z699,Z699⟩,⟨(R u94 (R u89 Z1315 89) 94),Z3873,(R u94 (R u89 Z1315 89) 94),(R u94 (R u89 Z1315 89) 94)⟩,(R u104 Z1954 104)⟩,⟨⟨Z258,Z2797,Z258,Z258⟩,⟨Z894,Z3452,Z894,Z894⟩,Z1436,(R u46 (R u41 Z2122 41) 46)⟩,⟨⟨Z342,Z3004,Z342,Z342⟩,⟨Z1017,Z3614,Z1017,Z1017⟩,Z1581,Z2261⟩,⟨⟨Z555,(R u46 Z3175 46),Z555,Z555⟩,⟨(R Z1169 u24 24),Z3759,(R Z1169 u24 24),(R Z1169 u24 24)⟩,Z1772,Z2416⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z2484 u110 110),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z589,Z3244,Z589,Z589⟩,⟨Z1198,Z3792,Z1198,Z1198⟩,Z1826⟩,⟨⟨Z177,(R u49 Z2686 49),Z177,Z177⟩,⟨Z755,Z3347,Z755,Z755⟩,⟨(R u25 Z1357 25),Z3904,(R u25 Z1357 25),(R u25 Z1357 25)⟩,(R u104 Z2005 104)⟩,⟨⟨Z286,Z2829,Z286,Z286⟩,⟨(R Z933 u81 81),Z3506,(R Z933 u81 81),(R Z933 u81 81)⟩,(R u89 Z1485 89),(R u41 Z2182 41)⟩,⟨⟨(R u104 Z392 104),Z3045,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1058,Z3654,Z1058,Z1058⟩,(R (R (R Z1627 u16 16) u24 24) u30 30),(R u41 Z2293 41)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u49 Z2529 49),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z616,Z3292,Z616,Z616⟩,⟨Z1241,Z3828,Z1241,Z1241⟩,(R Z1868 u116 116)⟩,⟨⟨(R u1 Z199 1),(R Z2731 u118 118),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z776,Z3393,Z776,Z776⟩,Z1401,(R u104 Z2064 104)⟩,⟨⟨Z304,(R (R (R Z2866 u24 24) u40 40) u64 64),Z304,Z304⟩,⟨Z968,Z3538,Z968,Z968⟩,(R u94 Z1542 94),Z2221⟩,⟨⟨(R Z483 u9 9),Z3081,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1102,Z3682,Z1102,Z1102⟩,Z1657,(R u46 Z2347 46)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u49 Z2588 49),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z647,Z3308,Z647,Z647⟩,⟨(R u89 Z1272 89),Z3860,(R u89 Z1272 89),(R u89 Z1272 89)⟩,(R u46 Z1929 46)⟩,⟨⟨(R u65 Z233 65),Z2754,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z819,Z3430,Z819,Z819⟩,Z1418,(R u104 Z2081 104)⟩,⟨⟨Z326,Z2984,Z326,Z326⟩,⟨Z998,Z3582,Z998,Z998⟩,Z1561,Z2242⟩,⟨⟨Z530,Z3121,Z530,Z530⟩,⟨(R u94 Z1138 94),Z3729,(R u94 Z1138 94),(R u94 Z1138 94)⟩,Z1751,Z2396⟩⟩,⟨⟨⟨Z152,Z2637,Z152,Z152⟩,⟨(R u94 Z709 94),Z3324,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u94 (R u89 Z1319 89) 94),Z3877,(R u94 (R u89 Z1319 89) 94),(R u94 (R u89 Z1319 89) 94)⟩,Z1988⟩,⟨⟨Z262,Z2804,Z262,Z262⟩,⟨Z898,Z3460,Z898,Z898⟩,Z1440,(R u41 Z2126 41)⟩,⟨⟨Z346,Z3009,Z346,Z346⟩,⟨Z1023,Z3618,Z1023,Z1023⟩,Z1585,Z2265⟩,⟨⟨(R Z560 u73 73),(R u94 Z3191 94),(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R Z1173 u24 24),Z3763,(R Z1173 u24 24),(R Z1173 u24 24)⟩,Z1782,Z2426⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z2434 u109 109),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z569,Z3226,Z569,Z569⟩,⟨Z1180,Z3771,Z1180,Z1180⟩,(R Z1791 u33 33)⟩,⟨⟨Z157,Z2642,Z157,Z157⟩,⟨Z736,Z3330,Z736,Z736⟩,⟨(R u89 Z1324 89),Z3883,(R u89 Z1324 89),(R u89 Z1324 89)⟩,Z1993⟩,⟨⟨Z269,Z2815,Z269,Z269⟩,⟨Z903,Z3467,Z903,Z903⟩,(R u25 Z1458 25),(R u105 Z2151 105)⟩,⟨⟨Z354,(R Z3023 u57 57),Z354,Z354⟩,⟨(R Z1039 u116 116),Z3637,(R Z1039 u116 116),(R Z1039 u116 116)⟩,Z1593,Z2270⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u113 Z2506 113),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z599,Z3253,Z599,Z599⟩,⟨Z1230,Z3800,Z1230,Z1230⟩,Z1838⟩,⟨⟨Z183,(R u49 Z2694 49),Z183,Z183⟩,⟨Z763,Z3361,Z763,Z763⟩,⟨(R u89 Z1371 89),Z3911,(R u89 Z1371 89),(R u89 Z1371 89)⟩,(R u104 Z2011 104)⟩,⟨⟨Z291,Z2834,Z291,Z291⟩,⟨Z943,Z3515,Z943,Z943⟩,(R u94 Z1528 94),Z2195⟩,⟨⟨Z459,Z3056,Z459,Z459⟩,⟨Z1071,Z3665,Z1071,Z1071⟩,(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),(R u46 Z2333 46)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u113 Z2556 113),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z622,Z3297,Z622,Z622⟩,⟨Z1246,Z3842,Z1246,Z1246⟩,Z1880⟩,⟨⟨(R u1 Z207 1),Z2743,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z808,Z3412,Z808,Z808⟩,Z1406,(R u104 Z2069 104)⟩,⟨⟨Z309,Z2946,Z309,Z309⟩,⟨Z979,Z3553,Z979,Z979⟩,(R u94 Z1547 94),Z2231⟩,⟨⟨Z499,(R Z3102 u116 116),Z499,Z499⟩,⟨(R Z1118 u24 24),Z3697,(R Z1118 u24 24),(R Z1118 u24 24)⟩,Z1726,(R u46 Z2354 46)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u113 Z2612 113),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z670 u73 73) u109 109),Z3313,(R (R Z670 u73 73) u109 109),(R (R Z670 u73 73) u109 109)⟩,⟨(R u25 Z1290 25),Z3866,(R u25 Z1290 25),(R u25 Z1290 25)⟩,Z1934⟩,⟨⟨Z247,Z2790,Z247,Z247⟩,⟨Z824,Z3437,Z824,Z824⟩,Z1429,(R u105 Z2101 105)⟩,⟨⟨Z332,Z2990,Z332,Z332⟩,⟨Z1009,Z3591,Z1009,Z1009⟩,Z1569,Z2254⟩,⟨⟨(R Z538 u9 9),Z3140,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1161,Z3746,Z1161,Z1161⟩,(R Z1760 u97 97),Z2401⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u104 Z2466 104),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z579,Z3231,Z579,Z579⟩,⟨Z1189,Z3778,Z1189,Z1189⟩,Z1800⟩,⟨⟨Z161,Z2646,Z161,Z161⟩,⟨Z744,Z3335,Z744,Z744⟩,⟨(R u25 Z1344 25),Z3893,(R u25 Z1344 25),(R u25 Z1344 25)⟩,Z1997⟩,⟨⟨Z276,Z2819,Z276,Z276⟩,⟨Z920,Z3495,Z920,Z920⟩,(R u25 Z1465 25),Z2170⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3032,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1044,Z3644,Z1044,Z1044⟩,Z1597,Z2274⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2522,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z606,Z3258,Z606,Z606⟩,⟨Z1234,Z3810,Z1234,Z1234⟩,(R Z1843 u40 40)⟩,⟨⟨Z187,Z2705,Z187,Z187⟩,⟨Z769,Z3375,Z769,Z769⟩,(R u89 Z1381 89),(R u104 Z2057 104)⟩,⟨⟨Z295,Z2839,Z295,Z295⟩,⟨Z953,Z3525,Z953,Z953⟩,(R u94 Z1535 94),(R u105 Z2200 105)⟩,⟨⟨Z473,Z3072,Z473,Z473⟩,⟨Z1082,Z3671,Z1082,Z1082⟩,Z1637,(R u46 Z2340 46)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2575,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z634,Z3301,Z634,Z634⟩,⟨Z1250,Z3850,Z1250,Z1250⟩,Z1900⟩,⟨⟨Z218,Z2747,Z218,Z218⟩,⟨Z812,Z3418,Z812,Z812⟩,Z1410,(R u104 Z2073 104)⟩,⟨⟨Z316,Z2960,Z316,Z316⟩,⟨(R Z986 u81 81),Z3560,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1553,Z2235⟩,⟨⟨(R Z510 u73 73),Z3107,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u94 Z1123 94),Z3704,(R u94 Z1123 94),(R u94 Z1123 94)⟩,Z1731,Z2386⟩⟩,⟨⟨⟨Z141,(R u113 Z2616 113),Z141,Z141⟩,⟨(R u46 Z680 46),Z3317,(R u46 Z680 46),(R u46 Z680 46)⟩,⟨(R u25 Z1297 25),Z3870,(R u25 Z1297 25),(R u25 Z1297 25)⟩,(R u46 Z1944 46)⟩,⟨⟨Z255,Z2794,Z255,Z255⟩,⟨Z828,Z3446,Z828,Z828⟩,Z1433,(R u41 Z2119 41)⟩,⟨⟨Z336,(R Z2996 u121 121),Z336,Z336⟩,⟨(R Z1014 u24 24),Z3611,(R Z1014 u24 24),(R Z1014 u24 24)⟩,Z1573,Z2258⟩,⟨⟨Z546,Z3158,Z546,Z546⟩,⟨Z1165,Z3755,Z1165,Z1165⟩,Z1765,Z2413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u104 Z2478 104),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z586 u16 16),(R Z3235 u64 64),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1195,Z3784,Z1195,Z1195⟩,Z1818⟩,⟨⟨Z173,Z2652,Z173,Z173⟩,⟨(R Z748 u16 16),Z3340,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u25 Z1354 25),Z3901,(R u25 Z1354 25),(R u25 Z1354 25)⟩,(R Z2001 u40 40)⟩,⟨⟨Z283,Z2823,Z283,Z283⟩,⟨Z924,Z3501,Z924,Z924⟩,(R u94 (R u89 Z1478 89) 94),(R u41 Z2174 41)⟩,⟨⟨(R u104 Z386 104),Z3042,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1051,Z3651,Z1051,Z1051⟩,Z1602,(R u46 (R u41 Z2283 41) 46)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u49 Z2526 49),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z613,Z3262,Z613,Z613⟩,⟨Z1238,Z3823,Z1238,Z1238⟩,(R u104 Z1851 104)⟩,⟨⟨Z193,(R u113 Z2724 113),Z193,Z193⟩,⟨Z773,Z3388,Z773,Z773⟩,Z1394,(R u104 Z2061 104)⟩,⟨⟨Z300,(R (R Z2863 u24 24) u40 40),Z300,Z300⟩,⟨(R Z960 u17 17),Z3533,(R Z960 u17 17),(R Z960 u17 17)⟩,(R u94 Z1539 94),(R u105 Z2210 105)⟩,⟨⟨(R Z480 u9 9),Z3076,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R Z1093 u81 81),Z3677,(R Z1093 u81 81),(R Z1093 u81 81)⟩,(R u94 Z1646 94),(R u46 Z2344 46)⟩⟩,⟨⟨⟨Z113,(R u49 Z2579 49),Z113,Z113⟩,⟨(R Z643 u9 9),Z3305,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u25 Z1257 25),Z3856,(R u25 Z1257 25),(R u25 Z1257 25)⟩,(R (R Z1918 u97 97) u109 109)⟩,⟨⟨(R u65 Z227 65),Z2751,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z816,Z3425,Z816,Z816⟩,Z1414,(R u104 Z2077 104)⟩,⟨⟨Z320,(R Z2970 u57 57),Z320,Z320⟩,⟨Z992,Z3570,Z992,Z992⟩,Z1558,Z2239⟩,⟨⟨Z519,Z3114,Z519,Z519⟩,⟨(R u94 Z1129 94),Z3724,(R u94 Z1129 94),(R u94 Z1129 94)⟩,(R Z1737 u33 33),Z2390⟩⟩,⟨⟨⟨Z149,Z2634,Z149,Z149⟩,⟨Z702,Z3321,Z702,Z702⟩,⟨(R u89 Z1316 89),Z3874,(R u89 Z1316 89),(R u89 Z1316 89)⟩,(R u104 Z1963 104)⟩,⟨⟨Z259,Z2801,Z259,Z259⟩,⟨Z895,Z3455,Z895,Z895⟩,Z1437,(R u46 (R u41 Z2123 41) 46)⟩,⟨⟨Z343,Z3005,Z343,Z343⟩,⟨Z1018,Z3615,Z1018,Z1018⟩,Z1582,Z2262⟩,⟨⟨Z556,(R (R Z3180 u30 30) u64 64),Z556,Z556⟩,⟨(R Z1170 u24 24),Z3760,(R Z1170 u24 24),(R Z1170 u24 24)⟩,Z1773,Z2417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u49 Z2490 49),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z590 u16 16),Z3248,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1199,Z3793,Z1199,Z1199⟩,Z1827⟩,⟨⟨Z178,(R u49 Z2687 49),Z178,Z178⟩,⟨Z756,Z3351,Z756,Z756⟩,⟨Z1366,Z3907,Z1366,Z1366⟩,(R u104 Z2006 104)⟩,⟨⟨Z287,Z2830,Z287,Z287⟩,⟨(R Z934 u81 81),Z3509,(R Z934 u81 81),(R Z934 u81 81)⟩,(R u89 Z1486 89),(R u41 Z2183 41)⟩,⟨⟨(R u104 Z395 104),(R Z3046 u121 121),(R u104 Z395 104),(R u104 Z395 104)⟩,⟨(R Z1065 u17 17),Z3656,(R Z1065 u17 17),(R Z1065 u17 17)⟩,(R (R (R Z1628 u24 24) u30 30) u64 64),(R u41 Z2294 41)⟩⟩,⟨⟨⟨Z87,(R u49 Z2530 49),Z87,Z87⟩,⟨Z617,Z3293,Z617,Z617⟩,⟨Z1242,Z3829,Z1242,Z1242⟩,Z1871⟩,⟨⟨(R u1 Z200 1),Z2736,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z804,Z3394,Z804,Z804⟩,Z1402,(R u104 Z2065 104)⟩,⟨⟨Z305,(R u104 Z2874 104),Z305,Z305⟩,⟨Z969,Z3539,Z969,Z969⟩,(R u94 Z1543 94),Z2223⟩,⟨⟨(R Z484 u9 9),Z3082,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1105,Z3683,Z1105,Z1105⟩,Z1712,(R u46 Z2348 46)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u49 Z2589 49),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z652,Z3309,Z652,Z652⟩,⟨(R u89 Z1273 89),Z3861,(R u89 Z1273 89),(R u89 Z1273 89)⟩,Z1930⟩,⟨⟨(R u65 Z237 65),Z2755,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z820,Z3432,Z820,Z820⟩,Z1425,(R u41 Z2085 41)⟩,⟨⟨Z328,Z2985,Z328,Z328⟩,⟨Z999,Z3585,Z999,Z999⟩,Z1562,Z2243⟩,⟨⟨Z531,(R Z3130 u57 57),Z531,Z531⟩,⟨(R Z1144 u118 118),Z3730,(R Z1144 u118 118),(R Z1144 u118 118)⟩,Z1752,Z2397⟩⟩,⟨⟨⟨Z153,Z2638,Z153,Z153⟩,⟨(R u94 Z711 94),Z3325,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u94 (R u89 Z1320 89) 94),Z3879,(R u94 (R u89 Z1320 89) 94),(R u94 (R u89 Z1320 89) 94)⟩,Z1989⟩,⟨⟨Z263,Z2805,Z263,Z263⟩,⟨Z899,Z3462,Z899,Z899⟩,Z1441,(R u41 Z2127 41)⟩,⟨⟨Z348,Z3016,Z348,Z348⟩,⟨Z1029,Z3619,Z1029,Z1029⟩,Z1586,Z2266⟩,⟨⟨(R Z562 u73 73),(R (R Z3205 u110 110) u118 118),(R Z562 u73 73),(R Z562 u73 73)⟩,⟨Z1174,Z3764,Z1174,Z1174⟩,Z1783,Z2427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2435,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z573,Z3227,Z573,Z573⟩,⟨Z1185,Z3773,Z1185,Z1185⟩,Z1797⟩,⟨⟨Z158,Z2643,Z158,Z158⟩,⟨Z741,Z3331,Z741,Z741⟩,⟨Z1341,Z3884,Z1341,Z1341⟩,Z1994⟩,⟨⟨Z270,Z2816,Z270,Z270⟩,⟨(R Z906 u17 17),Z3488,(R Z906 u17 17),(R Z906 u17 17)⟩,(R u25 Z1459 25),(R u105 Z2152 105)⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z3025 u57 57),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R Z1040 u116 116),Z3639,(R Z1040 u116 116),(R Z1040 u116 116)⟩,Z1594,Z2271⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u113 Z2507 113),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z600,Z3254,Z600,Z600⟩,⟨Z1231,Z3801,Z1231,Z1231⟩,(R Z1839 u40 40)⟩,⟨⟨Z184,(R u49 Z2698 49),Z184,Z184⟩,⟨Z766,Z3363,Z766,Z766⟩,⟨(R u89 Z1378 89),Z3914,(R u89 Z1378 89),(R u89 Z1378 89)⟩,(R u104 Z2012 104)⟩,⟨⟨Z292,Z2836,Z292,Z292⟩,⟨Z944,Z3521,Z944,Z944⟩,(R u94 Z1529 94),(R u105 Z2197 105)⟩,⟨⟨Z470,Z3060,Z470,Z470⟩,⟨Z1072,Z3666,Z1072,Z1072⟩,(R u94 Z1634 94),(R u46 Z2337 46)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u113 Z2557 113),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z628,Z3298,Z628,Z628⟩,⟨Z1247,Z3847,Z1247,Z1247⟩,Z1886⟩,⟨⟨(R u1 Z211 1),Z2744,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z809,Z3413,Z809,Z809⟩,Z1407,(R u104 Z2070 104)⟩,⟨⟨Z310,Z2957,Z310,Z310⟩,⟨Z980,Z3555,Z980,Z980⟩,(R u94 Z1548 94),Z2232⟩,⟨⟨Z500,(R Z3103 u116 116),Z500,Z500⟩,⟨(R (R Z1119 u24 24) u30 30),Z3699,(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,Z1727,Z2382⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u113 Z2613 113),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z671,Z3314,Z671,Z671⟩,⟨(R u25 Z1291 25),Z3867,(R u25 Z1291 25),(R u25 Z1291 25)⟩,(R u46 Z1941 46)⟩,⟨⟨Z249,Z2791,Z249,Z249⟩,⟨Z825,Z3439,Z825,Z825⟩,Z1430,(R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u109 109) u121 121)⟩,⟨⟨Z333,Z2991,Z333,Z333⟩,⟨(R Z1010 u24 24),Z3594,(R Z1010 u24 24),(R Z1010 u24 24)⟩,Z1570,Z2255⟩,⟨⟨Z543,Z3146,Z543,Z543⟩,⟨Z1162,Z3749,Z1162,Z1162⟩,(R Z1761 u97 97),Z2402⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2467,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z580,(R Z3232 u64 64),Z580,Z580⟩,⟨Z1190,Z3780,Z1190,Z1190⟩,(R Z1813 u97 97)⟩,⟨⟨Z162,Z2647,Z162,Z162⟩,⟨(R Z745 u16 16),Z3337,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u25 Z1345 25),Z3896,(R u25 Z1345 25),(R u25 Z1345 25)⟩,(R Z1998 u40 40)⟩,⟨⟨Z277,Z2820,Z277,Z277⟩,⟨Z921,Z3496,Z921,Z921⟩,(R u25 Z1466 25),(R u41 Z2171 41)⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3033,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1045,Z3645,Z1045,Z1045⟩,Z1598,(R u46 (R u41 Z2277 41) 46)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u49 Z2523 49),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z608,Z3259,Z608,Z608⟩,⟨Z1235,Z3813,Z1235,Z1235⟩,(R Z1844 u40 40)⟩,⟨⟨Z189,(R u113 Z2718 113),Z189,Z189⟩,⟨Z770,Z3380,Z770,Z770⟩,(R u89 Z1382 89),(R u104 Z2058 104)⟩,⟨⟨Z296,Z2840,Z296,Z296⟩,⟨Z954,Z3528,Z954,Z954⟩,(R u94 Z1536 94),(R u105 Z2207 105)⟩,⟨⟨Z474,(R Z3073 u64 64),Z474,Z474⟩,⟨Z1083,Z3672,Z1083,Z1083⟩,(R u94 Z1643 94),(R u46 Z2341 46)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u49 Z2576 49),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z639 u9 9),Z3302,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨Z1251,Z3852,Z1251,Z1251⟩,Z1901⟩,⟨⟨(R u65 Z221 65),Z2748,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z813,Z3420,Z813,Z813⟩,Z1411,(R u104 Z2074 104)⟩,⟨⟨Z317,Z2961,Z317,Z317⟩,⟨(R Z988 u81 81),Z3561,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1555,Z2236⟩,⟨⟨Z512,Z3108,Z512,Z512⟩,⟨Z1124,Z3706,Z1124,Z1124⟩,Z1732,Z2387⟩⟩,⟨⟨⟨Z146,(R u113 Z2617 113),Z146,Z146⟩,⟨(R u46 Z689 46),Z3318,(R u46 Z689 46),(R u46 Z689 46)⟩,⟨(R u25 Z1298 25),Z3871,(R u25 Z1298 25),(R u25 Z1298 25)⟩,(R Z1947 u40 40)⟩,⟨⟨Z256,Z2795,Z256,Z256⟩,⟨Z829,Z3447,Z829,Z829⟩,Z1434,(R u41 Z2120 41)⟩,⟨⟨Z340,(R Z2997 u121 121),Z340,Z340⟩,⟨(R Z1015 u24 24),Z3612,(R Z1015 u24 24),(R Z1015 u24 24)⟩,Z1575,Z2259⟩,⟨⟨Z547,(R u46 Z3164 46),Z547,Z547⟩,⟨Z1167,Z3756,Z1167,Z1167⟩,Z1770,Z2414⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u104 Z2479 104),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z587 u16 16),(R Z3236 u64 64),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1196,Z3789,Z1196,Z1196⟩,Z1820⟩,⟨⟨Z175,Z2681,Z175,Z175⟩,⟨(R Z749 u16 16),Z3341,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u25 Z1355 25),Z3902,(R u25 Z1355 25),(R u25 Z1355 25)⟩,(R Z2002 u40 40)⟩,⟨⟨Z284,Z2827,Z284,Z284⟩,⟨Z925,Z3503,Z925,Z925⟩,(R u94 (R u89 Z1479 89) 94),Z2177⟩,⟨⟨(R u104 Z388 104),Z3043,(R u104 Z388 104),(R u104 Z388 104)⟩,⟨Z1052,Z3652,Z1052,Z1052⟩,Z1605,(R u41 Z2287 41)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u49 Z2527 49),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z614,Z3263,Z614,Z614⟩,⟨Z1239,Z3826,Z1239,Z1239⟩,(R u104 Z1855 104)⟩,⟨⟨Z194,(R u113 Z2725 113),Z194,Z194⟩,⟨Z774,Z3390,Z774,Z774⟩,Z1399,(R u104 Z2062 104)⟩,⟨⟨Z302,(R (R (R Z2864 u24 24) u40 40) u64 64),Z302,Z302⟩,⟨(R Z962 u17 17),Z3534,(R Z962 u17 17),(R Z962 u17 17)⟩,(R u94 Z1540 94),(R u105 Z2211 105)⟩,⟨⟨(R Z481 u9 9),(R Z3077 u64 64),(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R Z1094 u81 81),Z3679,(R Z1094 u81 81),(R Z1094 u81 81)⟩,(R u94 Z1647 94),(R u46 Z2345 46)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u49 Z2586 49),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z644 u9 9),Z3306,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u25 Z1261 25),Z3857,(R u25 Z1261 25),(R u25 Z1261 25)⟩,(R (R Z1923 u97 97) u109 109)⟩,⟨⟨(R u65 Z231 65),Z2752,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z817,Z3427,Z817,Z817⟩,Z1415,(R u104 Z2078 104)⟩,⟨⟨Z321,(R Z2971 u57 57),Z321,Z321⟩,⟨Z993,Z3577,Z993,Z993⟩,Z1559,Z2240⟩,⟨⟨Z521,Z3119,Z521,Z521⟩,⟨(R u94 Z1132 94),Z3725,(R u94 Z1132 94),(R u94 Z1132 94)⟩,Z1749,Z2391⟩⟩,⟨⟨⟨Z150,Z2635,Z150,Z150⟩,⟨(R u94 Z703 94),Z3322,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u89 Z1317 89),Z3875,(R u89 Z1317 89),(R u89 Z1317 89)⟩,(R (R Z1975 u110 110) u118 118)⟩,⟨⟨Z260,Z2802,Z260,Z260⟩,⟨Z896,Z3456,Z896,Z896⟩,Z1438,(R u46 (R u41 Z2124 41) 46)⟩,⟨⟨Z344,Z3006,Z344,Z344⟩,⟨Z1020,Z3616,Z1020,Z1020⟩,Z1583,Z2263⟩,⟨⟨Z557,Z3185,Z557,Z557⟩,⟨(R Z1171 u24 24),Z3761,(R Z1171 u24 24),(R Z1171 u24 24)⟩,Z1774,Z2418⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R u49 Z2491 49),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z591 u16 16),Z3249,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1200,Z3794,Z1200,Z1200⟩,Z1828⟩,⟨⟨Z179,(R u49 Z2688 49),Z179,Z179⟩,⟨Z759,Z3355,Z759,Z759⟩,⟨(R u89 Z1368 89),Z3908,(R u89 Z1368 89),(R u89 Z1368 89)⟩,(R u104 Z2007 104)⟩,⟨⟨Z288,Z2831,Z288,Z288⟩,⟨Z936,Z3510,Z936,Z936⟩,(R u89 Z1490 89),(R u41 Z2184 41)⟩,⟨⟨(R u104 Z397 104),(R Z3049 u121 121),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R Z1067 u17 17),Z3658,(R Z1067 u17 17),(R Z1067 u17 17)⟩,(R (R (R Z1629 u16 16) u30 30) u64 64),(R u41 Z2295 41)⟩⟩,⟨⟨⟨Z88,(R u49 Z2531 49),Z88,Z88⟩,⟨Z618,Z3294,Z618,Z618⟩,⟨Z1243,Z3830,Z1243,Z1243⟩,Z1873⟩,⟨⟨(R u1 Z201 1),Z2737,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z805,Z3395,Z805,Z805⟩,Z1403,(R u104 Z2066 104)⟩,⟨⟨Z306,(R u104 Z2876 104),Z306,Z306⟩,⟨Z970,Z3540,Z970,Z970⟩,(R u94 Z1544 94),Z2228⟩,⟨⟨Z496,(R Z3099 u116 116),Z496,Z496⟩,⟨Z1114,Z3684,Z1114,Z1114⟩,Z1723,(R u46 Z2349 46)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u49 Z2590 49),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z658,Z3310,Z658,Z658⟩,⟨(R u89 Z1277 89),Z3862,(R u89 Z1277 89),(R u89 Z1277 89)⟩,Z1931⟩,⟨⟨(R u65 Z238 65),Z2759,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z821,Z3433,Z821,Z821⟩,Z1426,(R u41 Z2086 41)⟩,⟨⟨Z329,Z2986,Z329,Z329⟩,⟨Z1003,Z3586,Z1003,Z1003⟩,Z1563,Z2245⟩,⟨⟨(R Z533 u9 9),(R Z3131 u57 57),(R Z533 u9 9),(R Z533 u9 9)⟩,⟨Z1148,Z3732,Z1148,Z1148⟩,Z1755,Z2398⟩⟩,⟨⟨⟨Z154,Z2639,Z154,Z154⟩,⟨(R u94 Z714 94),Z3326,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u94 (R u89 Z1321 89) 94),Z3880,(R u94 (R u89 Z1321 89) 94),(R u94 (R u89 Z1321 89) 94)⟩,Z1990⟩,⟨⟨Z265,Z2806,Z265,Z265⟩,⟨Z900,Z3463,Z900,Z900⟩,Z1442,(R u105 Z2145 105)⟩,⟨⟨Z349,Z3017,Z349,Z349⟩,⟨Z1036,Z3620,Z1036,Z1036⟩,Z1587,Z2267⟩,⟨⟨(R Z564 u73 73),Z3211,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨Z1175,Z3765,Z1175,Z1175⟩,Z1784,Z2428⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R u46 Z2436 46),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z574,Z3229,Z574,Z574⟩,⟨Z1186,Z3774,Z1186,Z1186⟩,Z1798⟩,⟨⟨Z159,Z2644,Z159,Z159⟩,⟨Z742,Z3332,Z742,Z742⟩,⟨(R u25 Z1342 25),Z3885,(R u25 Z1342 25),(R u25 Z1342 25)⟩,Z1995⟩,⟨⟨Z272,Z2817,Z272,Z272⟩,⟨(R Z907 u17 17),Z3489,(R Z907 u17 17),(R Z907 u17 17)⟩,(R u25 Z1460 25),(R u105 Z2153 105)⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3030,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R Z1041 u116 116),Z3641,(R Z1041 u116 116),(R Z1041 u116 116)⟩,Z1595,Z2272⟩⟩,⟨⟨⟨Z61,(R u113 Z2511 113),Z61,Z61⟩,⟨Z601,Z3256,Z601,Z601⟩,⟨Z1232,Z3803,Z1232,Z1232⟩,(R Z1840 u40 40)⟩,⟨⟨Z185,(R u49 Z2699 49),Z185,Z185⟩,⟨Z767,Z3370,Z767,Z767⟩,⟨(R u89 Z1379 89),Z3915,(R u89 Z1379 89),(R u89 Z1379 89)⟩,(R u104 Z2013 104)⟩,⟨⟨Z293,Z2837,Z293,Z293⟩,⟨Z945,Z3522,Z945,Z945⟩,(R u94 Z1530 94),(R u105 Z2198 105)⟩,⟨⟨Z471,Z3062,Z471,Z471⟩,⟨Z1076,Z3668,Z1076,Z1076⟩,(R u94 Z1635 94),(R u46 Z2338 46)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u113 Z2558 113),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z632,Z3299,Z632,Z632⟩,⟨Z1248,Z3848,Z1248,Z1248⟩,(R Z1896 u33 33)⟩,⟨⟨(R u1 Z212 1),Z2745,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z810,Z3415,Z810,Z810⟩,Z1408,(R u104 Z2071 104)⟩,⟨⟨Z314,Z2958,Z314,Z314⟩,⟨Z981,Z3557,Z981,Z981⟩,(R u94 Z1549 94),Z2233⟩,⟨⟨Z501,(R Z3104 u116 116),Z501,Z501⟩,⟨(R Z1120 u30 30),Z3701,(R Z1120 u30 30),(R Z1120 u30 30)⟩,Z1728,Z2384⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u113 Z2614 113),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z676,Z3315,Z676,Z676⟩,⟨(R u25 Z1292 25),Z3868,(R u25 Z1292 25),(R u25 Z1292 25)⟩,(R u46 Z1942 46)⟩,⟨⟨Z250,Z2792,Z250,Z250⟩,⟨Z826,Z3441,Z826,Z826⟩,Z1431,Z2117⟩,⟨⟨Z334,(R Z2994 u121 121),Z334,Z334⟩,⟨(R Z1011 u24 24),Z3608,(R Z1011 u24 24),(R Z1011 u24 24)⟩,Z1571,Z2256⟩,⟨⟨Z544,(R (R Z3156 u109 109) u121 121),Z544,Z544⟩,⟨Z1163,Z3752,Z1163,Z1163⟩,(R Z1762 u97 97),Z2405⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R u104 Z2469 104),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z581,(R Z3233 u64 64),Z581,Z581⟩,⟨Z1192,Z3782,Z1192,Z1192⟩,(R Z1815 u97 97)⟩,⟨⟨Z165,Z2648,Z165,Z165⟩,⟨(R Z746 u16 16),Z3338,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u25 Z1352 25),Z3897,(R u25 Z1352 25),(R u25 Z1352 25)⟩,(R Z1999 u40 40)⟩,⟨⟨Z281,Z2821,Z281,Z281⟩,⟨Z922,Z3498,Z922,Z922⟩,(R Z1471 u30 30),(R u41 Z2172 41)⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3034,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1046,Z3647,Z1046,Z1046⟩,Z1599,(R u46 (R u41 Z2281 41) 46)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u49 Z2524 49),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z609,Z3260,Z609,Z609⟩,⟨Z1236,Z3814,Z1236,Z1236⟩,(R u104 Z1845 104)⟩,⟨⟨Z190,(R u113 Z2719 113),Z190,Z190⟩,⟨Z771,Z3384,Z771,Z771⟩,(R u89 Z1383 89),(R u104 Z2059 104)⟩,⟨⟨Z297,(R (R Z2861 u40 40) u64 64),Z297,Z297⟩,⟨Z955,Z3530,Z955,Z955⟩,(R u94 Z1537 94),(R u105 Z2208 105)⟩,⟨⟨Z475,(R Z3074 u64 64),Z475,Z475⟩,⟨Z1084,Z3674,Z1084,Z1084⟩,(R u94 Z1644 94),(R u46 Z2342 46)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u49 Z2577 49),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z640 u9 9),Z3303,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨Z1253,Z3854,Z1253,Z1253⟩,Z1907⟩,⟨⟨(R u65 Z225 65),Z2749,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z814,Z3422,Z814,Z814⟩,Z1412,(R u104 Z2075 104)⟩,⟨⟨Z318,Z2964,Z318,Z318⟩,⟨Z989,Z3564,Z989,Z989⟩,Z1556,Z2237⟩,⟨⟨Z517,Z3109,Z517,Z517⟩,⟨(R u94 Z1126 94),Z3716,(R u94 Z1126 94),(R u94 Z1126 94)⟩,(R Z1733 u33 33),Z2388⟩⟩,⟨⟨⟨Z147,(R Z2626 u116 116),Z147,Z147⟩,⟨(R (R Z692 u16 16) u30 30),Z3319,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R Z1314 u30 30),Z3872,(R Z1314 u30 30),(R Z1314 u30 30)⟩,(R u104 Z1951 104)⟩,⟨⟨Z257,Z2796,Z257,Z257⟩,⟨Z883,Z3449,Z883,Z883⟩,Z1435,(R u41 Z2121 41)⟩,⟨⟨Z341,Z2999,Z341,Z341⟩,⟨Z1016,Z3613,Z1016,Z1016⟩,Z1579,Z2260⟩,⟨⟨Z548,(R u46 Z3166 46),Z548,Z548⟩,⟨Z1168,Z3758,Z1168,Z1168⟩,Z1771,Z2415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u104 Z2481 104),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z588 u16 16),Z3243,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1197,Z3791,Z1197,Z1197⟩,Z1822⟩,⟨⟨Z176,(R u49 Z2682 49),Z176,Z176⟩,⟨Z750,Z3343,Z750,Z750⟩,⟨(R u25 Z1356 25),Z3903,(R u25 Z1356 25),(R u25 Z1356 25)⟩,(R u104 Z2004 104)⟩,⟨⟨Z285,Z2828,Z285,Z285⟩,⟨(R Z930 u81 81),Z3505,(R Z930 u81 81),(R Z930 u81 81)⟩,(R u94 (R u89 Z1480 89) 94),(R u41 Z2181 41)⟩,⟨⟨(R u104 Z389 104),Z3044,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1056,Z3653,Z1056,Z1056⟩,Z1606,(R u41 Z2289 41)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u49 Z2528 49),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z615,Z3291,Z615,Z615⟩,⟨Z1240,Z3827,Z1240,Z1240⟩,(R u104 Z1862 104)⟩,⟨⟨(R u1 Z195 1),(R u113 Z2726 113),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z775,Z3392,Z775,Z775⟩,Z1400,(R u104 Z2063 104)⟩,⟨⟨Z303,(R (R (R Z2865 u24 24) u40 40) u64 64),Z303,Z303⟩,⟨Z967,Z3536,Z967,Z967⟩,(R u94 Z1541 94),(R u105 Z2212 105)⟩,⟨⟨(R Z482 u9 9),(R Z3078 u64 64),(R Z482 u9 9),(R Z482 u9 9)⟩,⟨Z1095,Z3680,Z1095,Z1095⟩,(R u94 Z1648 94),(R u46 Z2346 46)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u49 Z2587 49),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z646,Z3307,Z646,Z646⟩,⟨(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z3858,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57)⟩,Z1924⟩,⟨⟨(R u65 Z232 65),Z2753,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z818,Z3428,Z818,Z818⟩,Z1417,(R u104 Z2079 104)⟩,⟨⟨Z322,Z2983,Z322,Z322⟩,⟨Z997,Z3581,Z997,Z997⟩,Z1560,Z2241⟩,⟨⟨Z529,Z3120,Z529,Z529⟩,⟨(R u94 Z1135 94),Z3726,(R u94 Z1135 94),(R u94 Z1135 94)⟩,Z1750,Z2392⟩⟩,⟨⟨⟨Z151,Z2636,Z151,Z151⟩,⟨(R u94 Z705 94),Z3323,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u89 Z1318 89),Z3876,(R u89 Z1318 89),(R u89 Z1318 89)⟩,Z1977⟩,⟨⟨Z261,Z2803,Z261,Z261⟩,⟨Z897,Z3458,Z897,Z897⟩,Z1439,(R u41 Z2125 41)⟩,⟨⟨Z345,Z3007,Z345,Z345⟩,⟨Z1021,Z3617,Z1021,Z1021⟩,Z1584,Z2264⟩,⟨⟨Z558,(R u94 Z3188 94),Z558,Z558⟩,⟨(R Z1172 u24 24),Z3762,(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z1775,Z2425⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R u49 Z2495 49),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z593,Z3250,Z593,Z593⟩,⟨Z1228,Z3797,Z1228,Z1228⟩,Z1832⟩,⟨⟨Z181,(R u49 Z2692 49),Z181,Z181⟩,⟨Z761,Z3357,Z761,Z761⟩,⟨(R u89 Z1369 89),Z3909,(R u89 Z1369 89),(R u89 Z1369 89)⟩,(R u104 Z2009 104)⟩,⟨⟨Z289,Z2832,Z289,Z289⟩,⟨Z941,Z3512,Z941,Z941⟩,(R u89 Z1491 89),(R u41 Z2185 41)⟩,⟨⟨(R u104 Z398 104),(R Z3051 u121 121),(R u104 Z398 104),(R u104 Z398 104)⟩,⟨(R Z1068 u17 17),Z3660,(R Z1068 u17 17),(R Z1068 u17 17)⟩,(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),(R u46 Z2331 46)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u49 Z2532 49),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z620,Z3295,Z620,Z620⟩,⟨Z1244,Z3831,Z1244,Z1244⟩,Z1874⟩,⟨⟨(R u1 Z205 1),Z2738,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z806,Z3397,Z806,Z806⟩,Z1404,(R u104 Z2067 104)⟩,⟨⟨Z307,(R u104 Z2886 104),Z307,Z307⟩,⟨Z971,Z3542,Z971,Z971⟩,(R u94 Z1545 94),Z2229⟩,⟨⟨Z497,(R Z3100 u116 116),Z497,Z497⟩,⟨(R (R Z1116 u24 24) u30 30),Z3686,(R (R Z1116 u24 24) u30 30),(R (R Z1116 u24 24) u30 30)⟩,Z1724,(R u46 Z2350 46)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u49 Z2591 49),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z666 u73 73) u109 109),Z3311,(R (R Z666 u73 73) u109 109),(R (R Z666 u73 73) u109 109)⟩,⟨(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z3863,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121)⟩,(R u46 Z1932 46)⟩,⟨⟨(R u65 Z239 65),Z2787,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z822,Z3434,Z822,Z822⟩,Z1427,(R u41 Z2090 41)⟩,⟨⟨Z330,Z2988,Z330,Z330⟩,⟨Z1004,Z3587,Z1004,Z1004⟩,Z1567,Z2246⟩,⟨⟨(R Z535 u9 9),Z3133,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨Z1159,Z3742,Z1159,Z1159⟩,Z1756,Z2399⟩⟩,⟨⟨⟨Z155,Z2640,Z155,Z155⟩,⟨(R Z719 u110 110),Z3327,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u89 Z1322 89),Z3881,(R u89 Z1322 89),(R u89 Z1322 89)⟩,Z1991⟩,⟨⟨Z266,Z2807,Z266,Z266⟩,⟨Z901,Z3464,Z901,Z901⟩,Z1444,(R u105 Z2146 105)⟩,⟨⟨Z352,Z3018,Z352,Z352⟩,⟨(R Z1037 u116 116),Z3632,(R Z1037 u116 116),(R Z1037 u116 116)⟩,Z1588,Z2268⟩,⟨⟨Z565,Z3222,Z565,Z565⟩,⟨Z1177,Z3767,Z1177,Z1177⟩,(R Z1786 u33 33),(R Z2429 u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700597 ok700597)
