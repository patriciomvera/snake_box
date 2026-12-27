import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s700462 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 69826572574767) (lf 57349) (lf 57349)) (node (lf 31337759301641) (lf 3522857) (lf 31337759301641) (lf 31337759301641)) (lf 7852236853) (lf 112713499443340)) (node (node (lf 22541666164741) (lf 7986798679) (lf 22541666164741) (lf 22541666164741)) (node (lf 990878240020267148) (lf 3260747) (lf 990878240020267148) (lf 990878240020267148)) (lf 4094124075) (lf 7986733143)) (node (node (lf 9887797112474035109892) (lf 69826975227967) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 10847144912193109417990) (lf 3244397) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 9371810785588751548590) (lf 139103053717661)) (node (node (lf 149534722342924) (lf 3358987) (lf 149534722342924) (lf 149534722342924)) (node (lf 61027123585063) (lf 2064508) (lf 61027123585063) (lf 61027123585063)) (lf 127008023109831) (lf 15705358564))) (node (node (node (lf 2483200005) (lf 140203907735759) (lf 2483200005) (lf 2483200005)) (node (lf 972861642219094152) (lf 3326259) (lf 972861642219094152) (lf 972861642219094152)) (lf 7986421815) (lf 12322848423038629232654)) (node (node (lf 92918464454789) (lf 25233899576) (lf 92918464454789) (lf 92918464454789)) (node (lf 10551960982613777399822) (lf 3227987) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 1126004372998013082) (lf 9076798002144061472918)) (node (node (lf 13758603405) (lf 9445881521099734106302) (lf 13758603405) (lf 13758603405)) (node (lf 1333096278779019300) (lf 3342709) (lf 1333096278779019300) (lf 1333096278779019300)) (lf 1153027620231119024) (lf 69825498701855)) (node (node (lf 46730922074117) (lf 3178773) (lf 46730922074117) (lf 46730922074117)) (lf 131403384971431) (lf 118760746303684) (lf 7449927719))) (node (node (node (lf 1006706695) (lf 202317723713644) (lf 1006706695) (lf 1006706695)) (node (lf 10404369013426501148682) (lf 3211583) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 16577388711) (lf 999912930287337614)) (node (node (lf 1006739467) (lf 138555311341754) (lf 1006739467) (lf 1006739467)) (node (lf 999903581552427150) (lf 3490139) (lf 999903581552427150) (lf 999903581552427150)) (lf 35738356211743) (lf 8255168603)) (node (node (lf 43432789794823) (lf 1157564759124345024) (lf 43432789794823) (lf 43432789794823)) (node (lf 828759099802173576) (lf 3195259) (lf 828759099802173576) (lf 828759099802173576)) (lf 117111747322053) (lf 123710025097375)) (node (node (lf 117108525670533) (lf 3490073) (lf 117108525670533) (lf 117108525670533)) (lf 16174686383) (lf 12175328513094859710474) (lf 7315742763))) (node (node (node (lf 11208351879) (lf 7852433461) (lf 11208351879) (lf 11208351879)) (node (lf 51131384569877) (lf 3293509) (lf 51131384569877) (lf 51131384569877)) (lf 35737953443865) (lf 5704818709)) (node (node (lf 11476787339) (lf 14020088509751603462204) (lf 11476787339) (lf 11476787339)) (node (lf 15369412773) (lf 3195235) (lf 15369412773) (lf 15369412773)) (lf 106115691405471) (lf 68725987057741)) (node (node (lf 113811198697611) (lf 3350935) (lf 113811198697611) (lf 113811198697611)) (node (lf 102816082649227) (lf 3441023) (lf 102816082649227) (lf 102816082649227)) (lf 56630151028807) (lf 23623114844)) (node (node (lf 10256777044238889312262) (lf 3490079) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 8855301943827497287824) (lf 59929625468997) (lf 62129722712141)))) (node (node (node (node (lf 1106053) (lf 61030076637231) (lf 1106053) (lf 1106053)) (node (lf 1261038683667218452) (lf 3326251) (lf 1261038683667218452) (lf 1261038683667218452)) (lf 93091568025198314593222676) (lf 1695823)) (node (node (lf 40133852274697) (lf 140204310323415) (lf 40133852274697) (lf 40133852274697)) (node (lf 34636696870935) (lf 3391821) (lf 34636696870935) (lf 34636696870935)) (lf 4228341787) (lf 7986667543)) (node (node (lf 10537246859) (lf 14093884496544902529086) (lf 10537246859) (lf 10537246859)) (node (lf 100616656707719) (lf 3285391) (lf 100616656707719) (lf 100616656707719)) (lf 1581121) (lf 1135030266232471708)) (node (node (lf 97316511015049) (lf 3293453) (lf 97316511015049) (lf 97316511015049)) (lf 11142328850567594852390) (lf 1035945575865442438) (lf 7315693605))) (node (node (node (lf 9463472261) (lf 140203773485231) (lf 9463472261) (lf 9463472261)) (node (lf 972878684850651272) (lf 3359031) (lf 972878684850651272) (lf 972878684850651272)) (lf 3691307031) (lf 100949364644899552838074382)) (node (node (lf 110512261111941) (lf 69827377979483) (lf 110512261111941) (lf 110512261111941)) (node (lf 105014032031895) (lf 3391829) (lf 105014032031895) (lf 105014032031895)) (lf 35738221977629) (lf 123709622493385)) (node (node (lf 25839664226315) (lf 9408965512754617893054) (lf 25839664226315) (lf 25839664226315)) (node (lf 1333096278779002888) (lf 3252619) (lf 1333096278779002888) (lf 1333096278779002888)) (lf 1613893) (lf 69825364418639)) (node (node (lf 46732801187861) (lf 3293461) (lf 46732801187861) (lf 46732801187861)) (lf 105015105872015) (lf 118760746287240) (lf 13208400242012120989734))) (node (node (node (lf 1543626759) (lf 141303419363505) (lf 1543626759) (lf 1543626759)) (node (lf 102815008776331) (lf 3326271) (lf 102815008776331) (lf 102815008776331)) (lf 35737953558569) (lf 8781650092016033906830)) (node (node (lf 1812062219) (lf 68727732084797) (lf 1812062219) (lf 1812062219)) (node (lf 55528894308389) (lf 3211615) (lf 55528894308389) (lf 55528894308389)) (lf 69823350956063) (lf 8255135771)) (node (node (lf 81605370723245044522893318) (lf 1157563658807279808) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 58827831894059) (lf 3309947) (lf 58827831894059) (lf 58827831894059)) (lf 117111478853765) (lf 140202699579551)) (node (node (lf 954862087519248516) (lf 3277083) (lf 954862087519248516) (lf 954862087519248516)) (lf 106114751783057) (lf 113813212455051) (lf 8255266891))) (node (node (node (lf 13356032135) (lf 139104664461525) (lf 13356032135) (lf 13356032135)) (node (lf 10478164998020038606868) (lf 3227975) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 106115288719529) (lf 14564368581)) (node (node (lf 13624500363) (lf 1153060609606975708) (lf 13624500363) (lf 13624500363)) (node (lf 30239724216359) (lf 3342691) (lf 30239724216359) (lf 30239724216359)) (lf 140200686117047) (lf 51132995575837)) (node (node (lf 113811198828687) (lf 3457285) (lf 113811198828687) (lf 113811198828687)) (node (lf 11476967565) (lf 1179664) (lf 11476967565) (lf 11476967565)) (lf 56630687948871) (lf 1153045214564942040)) (node (node (lf 118208171548823) (lf 3309861) (lf 118208171548823) (lf 118208171548823)) (lf 168229171806260) (lf 12249124504285601153092) (lf 68727060930637)))) (node (node (node (node (lf 1089541) (lf 69826438094895) (lf 1089541) (lf 1089541)) (node (lf 84122774184073) (lf 3457327) (lf 84122774184073) (lf 84122774184073)) (lf 12148056213) (lf 61029271330891)) (node (node (lf 79791760605869319544422404) (lf 139654554501302) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 52231030431771) (lf 3539277) (lf 52231030431771) (lf 52231030431771)) (lf 8254873627) (lf 16577667287)) (node (node (lf 9731940485) (lf 141304358985975) (lf 9731940485) (lf 9731940485)) (node (lf 127005875364007) (lf 3457393) (lf 127005875364007) (lf 127005875364007)) (lf 1441187619047702584) (lf 53332690034767)) (node (node (lf 792713258540826760) (lf 3293455) (lf 792713258540826760) (lf 792713258540826760)) (lf 91277957943849737030778894) (lf 1477220814650114056) (lf 13134604257418382180388))) (node (node (node (lf 10000375941) (lf 131407143362735) (lf 10000375941) (lf 10000375941)) (node (lf 50029859676187) (lf 3359035) (lf 50029859676187) (lf 50029859676187)) (lf 12819308727) (lf 131406606491851)) (node (node (lf 110512261243017) (lf 69827243630683) (lf 110512261243017) (lf 110512261243017)) (node (lf 122608365592731) (lf 3539285) (lf 122608365592731) (lf 122608365592731)) (lf 11658630518499585720348) (lf 1008925627905638600)) (node (node (lf 43431850270727) (lf 141304358904033) (lf 43431850270727) (lf 43431850270727)) (node (lf 101716705222823) (lf 3375481) (lf 101716705222823) (lf 101716705222823)) (lf 55531042054213) (lf 105785658228184424664186958)) (node (node (lf 10182981059645553156100) (lf 3227927) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 8781505959783715651750) (lf 43435877294091) (lf 16577781959))) (node (node (node (lf 4764917767) (lf 140753663541424) (lf 4764917767) (lf 4764917767)) (node (lf 1286173) (lf 3440961) (lf 1286173) (lf 1286173)) (lf 3825655849) (lf 185823505596500)) (node (node (lf 5033385995) (lf 68727329366109) (lf 5033385995) (lf 5033385995)) (node (lf 1315106069458231300) (lf 3375457) (lf 1315106069458231300) (lf 1315106069458231300)) (lf 34638307647519) (lf 68725987057755)) (node (node (lf 87420906365063) (lf 3219847) (lf 87420906365063) (lf 87420906365063)) (node (lf 1342130966160039946) (lf 3416479) (lf 1342130966160039946) (lf 1342130966160039946)) (lf 125907840311429) (lf 1144037465621446814)) (node (node (lf 47830836387863) (lf 3440925) (lf 47830836387863) (lf 47830836387863)) (lf 16174686377) (lf 128656552321162) (lf 16846282987))) (node (node (node (lf 22541129293831) (lf 138554908639444) (lf 22541129293831) (lf 22541129293831)) (node (lf 86322065875085) (lf 3375433) (lf 86322065875085) (lf 86322065875085)) (lf 106115288703129) (lf 16443482325)) (node (node (lf 42332338626571) (lf 2089087) (lf 42332338626571) (lf 42332338626571)) (node (lf 56628540153895) (lf 3359079) (lf 56628540153895) (lf 56628540153895)) (lf 105015911243935) (lf 123709890928845)) (node (node (lf 7600842271574581174410) (lf 3358983) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 96768433094796) (lf 1376296) (lf 96768433094796) (lf 96768433094796)) (lf 12027736550504451858438) (lf 140752589652184)) (node (node (lf 100615985488007) (lf 3227943) (lf 100615985488007) (lf 100615985488007)) (lf 12483739828) (lf 100344827939107644646129676) (lf 1957999)))) (node (node (node (node (lf 4630585349) (lf 132507192090799) (lf 4630585349) (lf 4630585349)) (node (lf 119307280507017) (lf 3195187) (lf 119307280507017) (lf 119307280507017)) (lf 1499191) (lf 52232104501263)) (node (node (lf 92919001325703) (lf 25233899636) (lf 92919001325703) (lf 92919001325703)) (node (lf 52231030431759) (lf 3490127) (lf 52231030431759) (lf 52231030431759)) (lf 16845889723) (lf 14967038103)) (node (node (lf 13758505101) (lf 141304358887647) (lf 13758505101) (lf 13758505101)) (node (lf 1035927981128999046) (lf 3178869) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 141300197744825) (lf 69825498701911)) (node (node (lf 1220629) (lf 3440913) (lf 1220629) (lf 1220629)) (lf 97318524477583) (lf 180324806459400) (lf 134155788124324))) (node (node (node (lf 13221666949) (lf 9372022478413690945710) (lf 13221666949) (lf 13221666949)) (node (lf 50029859659787) (lf 3178813) (lf 50029859659787) (lf 50029859659787)) (lf 12819292327) (lf 122609439662223)) (node (node (lf 7379454317793297612932) (lf 140204713140411) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 855771350710796430) (lf 3539287) (lf 855771350710796430) (lf 855771350710796430)) (lf 35738356244527) (lf 6241869899)) (node (node (lf 25840603750411) (lf 141304224686273) (lf 25840603750411) (lf 25840603750411)) (node (lf 101716168319113) (lf 3473785) (lf 101716168319113) (lf 101716168319113)) (lf 55530505150469) (lf 123710025162959)) (node (node (lf 99516071190661) (lf 3375385) (lf 99516071190661) (lf 99516071190661)) (lf 8781505959233624260750) (lf 58829979639883) (lf 1925227))) (node (node (node (lf 10134560903) (lf 8389566549) (lf 10134560903) (lf 10134560903)) (node (lf 51129237069837) (lf 3547567) (lf 51129237069837) (lf 51129237069837)) (lf 4362543157) (lf 6241820741)) (node (node (lf 10403029131) (lf 14020088513050675347548) (lf 10403029131) (lf 10403029131)) (node (lf 15369314469) (lf 3490145) (lf 15369314469) (lf 15369314469)) (lf 96114251527134608856891438) (lf 68725718605853)) (node (node (lf 113810124972175) (lf 3285391) (lf 113810124972175) (lf 113810124972175)) (node (lf 15772016811) (lf 3539325) (lf 15772016811) (lf 15772016811)) (lf 1026937276696404100) (lf 193520556818524)) (node (node (lf 30238650327047) (lf 3359007) (lf 30238650327047) (lf 30238650327047)) (lf 106114751733905) (lf 59928551710789) (lf 16846250155))) (node (node (node (lf 40134925950983) (lf 2023543) (lf 40134925950983) (lf 40134925950983)) (node (lf 86321998758028) (lf 3490121) (lf 86321998758028) (lf 86321998758028)) (lf 864792845495992472) (lf 16443416725)) (node (node (lf 42333143965709) (lf 69827243663455) (lf 42333143965709) (lf 42333143965709)) (node (lf 56628003266567) (lf 3391851) (lf 56628003266567) (lf 56628003266567)) (lf 140200551833775) (lf 123709890863261)) (node (node (lf 9346855575561) (lf 3490055) (lf 9346855575561) (lf 9346855575561)) (node (lf 1433647) (lf 1671244) (lf 1433647) (lf 1433647)) (lf 113812943986823) (lf 194620672491620)) (node (node (lf 963870386419851398) (lf 3375401) (lf 963870386419851398) (lf 963870386419851398)) (lf 3825639445) (lf 121509793849485) (lf 69826572574823))))) (node (node (node (node (node (lf 90117) (lf 62129856700463) (lf 90117) (lf 90117)) (node (lf 31337759285257) (lf 3244331) (lf 31337759285257) (lf 31337759285257)) (lf 3557072917) (lf 120960038027404)) (node (node (lf 40133852209157) (lf 7986798647) (lf 40133852209157) (lf 40133852209157)) (node (lf 120956816359564) (lf 3293515) (lf 120956816359564) (lf 120956816359564)) (lf 4094124059) (lf 6376054807)) (node (node (lf 86321394720907) (lf 69826975096895) (lf 86321394720907) (lf 86321394720907)) (node (lf 100617059377319) (lf 3260781) (lf 100617059377319) (lf 100617059377319)) (lf 9371810785588751548574) (lf 139103053652125)) (node (node (lf 149534722342920) (lf 3457291) (lf 149534722342920) (lf 149534722342920)) (node (lf 61026049777679) (lf 2080894) (lf 61026049777679) (lf 61026049777679)) (lf 118211393151111) (lf 1876069))) (node (node (node (lf 4630683653) (lf 140203907735727) (lf 4630683653) (lf 4630683653)) (node (lf 972878684850667668) (lf 3391797) (lf 972878684850667668) (lf 972878684850667668)) (lf 4228309031) (lf 12322920480632667160590)) (node (node (lf 110510650499205) (lf 25233883192) (lf 110510650499205) (lf 110510650499205)) (node (lf 10551960982613777367054) (lf 3277139) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 35738222026781) (lf 123709622509769)) (node (node (lf 7526974222789667537028) (lf 9445881521099733975230) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1333088032240467976) (lf 3162487) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 140750441922744) (lf 69825364451407)) (node (node (lf 46732801155093) (lf 3195157) (lf 46732801155093) (lf 46732801155093)) (lf 105015105904783) (lf 110514207752328) (lf 7986798663))) (node (node (node (lf 1543577607) (lf 202317723713644) (lf 1543577607) (lf 1543577607)) (node (lf 87421711769739) (lf 3244351) (lf 87421711769739) (lf 87421711769739)) (lf 16577388695) (lf 1071970524325265550)) (node (node (lf 1812045835) (lf 139654822969530) (lf 1812045835) (lf 1812045835)) (node (lf 8191210140077751713934) (lf 3539291) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 69823350956087) (lf 6376087579)) (node (node (lf 43433863536647) (lf 1157564759124213952) (lf 43433863536647) (lf 43433863536647)) (node (lf 828759099802157192) (lf 3219847) (lf 828759099802157192) (lf 828759099802157192)) (lf 125907840344261) (lf 140202833862815)) (node (node (lf 117110136348821) (lf 3522841) (lf 117110136348821) (lf 117110136348821)) (lf 106114751783081) (lf 12175328519691929477130) (lf 8255299691))) (node (node (node (lf 13355835527) (lf 68727329300565) (lf 13355835527) (lf 13355835527)) (node (lf 51131384569869) (lf 3342661) (lf 51131384569869) (lf 51131384569869)) (lf 4362543145) (lf 7852433429)) (node (node (lf 13624270987) (lf 141304224768221) (lf 13624270987) (lf 13624270987)) (node (lf 15369281669) (lf 3228003) (lf 15369281669) (lf 15369281669)) (lf 140200686117051) (lf 53332555702301)) (node (node (lf 96217938911367) (lf 3416479) (lf 96217938911367) (lf 96217938911367)) (node (lf 1053944579064422538) (lf 3473791) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 43435608825863) (lf 141302345490653)) (node (node (lf 10256777044239291965446) (lf 3522847) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 450613) (lf 51132458639373) (lf 68726792478797)))) (node (node (node (node (lf 1138821) (lf 69826438291535) (lf 1138821) (lf 1138821)) (node (lf 10330428896601853558792) (lf 3359023) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12416622757) (lf 52232104534087)) (node (node (lf 40134926016521) (lf 140204310323383) (lf 40134926016521) (lf 40134926016521)) (node (lf 52228882915351) (lf 3440973) (lf 52228882915351) (lf 52228882915351)) (lf 8254906427) (lf 12618104422856248573974)) (node (node (lf 112710479093899) (lf 14093884496544902398014) (lf 112710479093899) (lf 112710479093899)) (node (lf 127005875314855) (lf 3375473) (lf 127005875314855) (lf 127005875314855)) (lf 35738356260921) (lf 1135030266232406172)) (node (node (lf 97316510998665) (lf 3326221) (lf 97316510998665) (lf 97316510998665)) (lf 11142328842320922066958) (lf 1646665) (lf 7852564549))) (node (node (node (lf 10000343173) (lf 131407411798191) (lf 10000343173) (lf 10000343173)) (node (lf 1269787) (lf 3424567) (lf 1269787) (lf 1269787)) (lf 7986405415) (lf 122609439695047)) (node (node (lf 92919001391241) (lf 69827377979451) (lf 92919001391241) (lf 92919001391241)) (node (lf 122606218076311) (lf 3424597) (lf 122606218076311) (lf 122606218076311)) (lf 68723839311925) (lf 123709622493337)) (node (node (lf 43431850270731) (lf 141304359002353) (lf 43431850270731) (lf 43431850270731)) (node (lf 97318121824421) (lf 3277175) (lf 97318121824421) (lf 97318121824421)) (lf 46734412161093) (lf 52232641437727)) (node (node (lf 10182836931263069331460) (lf 3326229) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 131404458746023) (lf 1663051) (lf 16577847527))) (node (node (node (lf 2617368583) (lf 17181843694) (lf 2617368583) (lf 2617368583)) (node (lf 86871888846986) (lf 3350935) (lf 86871888846986) (lf 86871888846986)) (lf 35737953558553) (lf 712789)) (node (node (lf 2885804043) (lf 68727732019293) (lf 2885804043) (lf 2885804043)) (node (lf 55528088969221) (lf 3244383) (lf 55528088969221) (lf 55528088969221)) (lf 34638576082975) (lf 104576584825608357357895706)) (node (node (lf 87420906365067) (lf 3162371) (lf 87420906365067) (lf 87420906365067)) (node (lf 58827026554891) (lf 3342715) (lf 58827026554891) (lf 58827026554891)) (lf 125907571875973) (lf 140202699514015)) (node (node (lf 1237015) (lf 3293467) (lf 1237015) (lf 1237015)) (lf 132504104607919) (lf 129206375243915) (lf 8255266859))) (node (node (node (lf 7305658333200028598407) (lf 139104664461493) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10478164998020038606860) (lf 3260743) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 106115288719513) (lf 16443449557)) (node (node (lf 7453250302387237781643) (lf 140754468946140) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 25841275035655) (lf 3391845) (lf 25841275035655) (lf 25841275035655)) (lf 106115691307167) (lf 68725718556701)) (node (node (lf 6420178585566483398790) (lf 3482023) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11879620749) (lf 1245208) (lf 11879620749) (lf 11879620749)) (lf 47834057990151) (lf 123709958095064)) (node (node (lf 100615582834823) (lf 3326245) (lf 100615582834823) (lf 100615582834823)) (lf 1499317) (lf 12249052438445024641036) (lf 68726792429645)))) (node (node (node (node (lf 872488965) (lf 110621361574202983892762670) (lf 872488965) (lf 872488965)) (node (lf 101715094462613) (lf 3506479) (lf 101715094462613) (lf 101715094462613)) (lf 16443154597) (lf 52232104534031)) (node (node (lf 84122371432583) (lf 139654554370230) (lf 84122371432583) (lf 84122371432583)) (node (lf 34636696838159) (lf 3359055) (lf 34636696838159) (lf 34636696838159)) (lf 94905178124558541550600218) (lf 14564384919)) (node (node (lf 112709673787525) (lf 141304358985967) (lf 112709673787525) (lf 112709673787525)) (node (lf 127005338427527) (lf 3482023) (lf 127005338427527) (lf 127005338427527)) (lf 175926223028284) (lf 69825498701915)) (node (node (lf 96766755192972) (lf 3326223) (lf 96766755192972) (lf 96766755192972)) (lf 105015240155307) (lf 1477220814650114056) (lf 16443547845))) (node (node (node (lf 11074117765) (lf 140203773255855) (lf 11074117765) (lf 11074117765)) (node (lf 50029725442059) (lf 3391803) (lf 50029725442059) (lf 50029725442059)) (lf 12416639143) (lf 122609439694991)) (node (node (lf 6198790635083801870468) (lf 13946297033705294348346) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 105014031999119) (lf 3359063) (lf 105014031999119) (lf 105014031999119)) (lf 11658900736126696767540) (lf 1008925627905638552)) (node (node (lf 25840603766799) (lf 141304358904001) (lf 25840603766799) (lf 25840603766799)) (node (lf 101716168335497) (lf 3408249) (lf 101716168335497) (lf 101716168335497)) (lf 46734143692805) (lf 105784551419033653416149022)) (node (node (lf 86321931657349) (lf 3277079) (lf 86321931657349) (lf 86321931657349)) (lf 8781442908838841073806) (lf 58829979623499) (lf 16577781927))) (node (node (node (lf 4765048839) (lf 17181843632) (lf 4765048839) (lf 4765048839)) (node (lf 15944730714125) (lf 3473729) (lf 15944730714125) (lf 15944730714125)) (lf 3825655833) (lf 1761493)) (node (node (lf 5033517067) (lf 68727329366077) (lf 5033517067) (lf 5033517067)) (node (lf 1315106070263537668) (lf 3408225) (lf 1315106070263537668) (lf 1315106070263537668)) (lf 69823216672815) (lf 53332555816989)) (node (node (lf 96216999387271) (lf 3227907) (lf 96216999387271) (lf 96216999387271)) (node (lf 1342130966965346314) (lf 3441021) (lf 1342130966965346314) (lf 1342130966965346314)) (lf 125908377182341) (lf 1144036915261587614)) (node (node (lf 30238247673863) (lf 3473693) (lf 30238247673863) (lf 30238247673863)) (lf 12953460881) (lf 128656686538890) (lf 16040943819))) (node (node (node (lf 40133315338247) (lf 138554908639412) (lf 40133315338247) (lf 40133315338247)) (node (lf 121506572230805) (lf 3408201) (lf 121506572230805) (lf 121506572230805)) (lf 101716973658265) (lf 14832803989)) (node (node (lf 42333143932939) (lf 69827243729007) (lf 42333143932939) (lf 42333143932939)) (node (lf 56627600613383) (lf 3424615) (lf 56627600613383) (lf 56627600613383)) (lf 140200551866543) (lf 139103322218709)) (node (node (lf 7600842271574581174406) (lf 3383707) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 11812552844) (lf 1425454) (lf 11812552844) (lf 11812552844)) (lf 12027736550504854511622) (lf 843877)) (node (node (lf 118208171532423) (lf 3260711) (lf 118208171532423) (lf 118208171532423)) (lf 1482805) (lf 12249124504285601103884) (lf 69826572574827)))) (node (node (node (node (lf 1409392645) (lf 140203907735783) (lf 1409392645) (lf 1409392645)) (node (lf 119309428007063) (lf 3227955) (lf 119309428007063) (lf 119309428007063)) (lf 4228325431) (lf 61028197523471)) (node (node (lf 110511187370119) (lf 206716105818168) (lf 110511187370119) (lf 110511187370119)) (node (lf 10551816850382935736334) (lf 3539279) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 12550758555) (lf 16577650887)) (node (node (lf 10537246853) (lf 141304358887615) (lf 10537246853) (lf 10537246853)) (node (lf 1035927981531652230) (lf 3195253) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 141300197744817) (lf 53332690001951)) (node (node (lf 15944596496389) (lf 3457297) (lf 15944596496389) (lf 15944596496389)) (lf 131404458762415) (lf 119310502125765) (lf 1892455))) (node (node (node (lf 13221798021) (lf 1974385) (lf 13221798021) (lf 13221798021)) (node (lf 50031738740763) (lf 3244349) (lf 50031738740763) (lf 50031738740763)) (lf 12819292311) (lf 131405532684431)) (node (node (lf 7379454317793767399558) (lf 140204578791611) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 999886538786652302) (lf 3359067) (lf 999886538786652302) (lf 999886538786652302)) (lf 35738356244511) (lf 8255152219)) (node (node (lf 43432789794827) (lf 141304224555201) (lf 43432789794827) (lf 43432789794827)) (node (lf 6789194545579406164104) (lf 3506553) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 11953940561512800755716) (lf 140202833862871)) (node (node (lf 117108257235077) (lf 3408153) (lf 117108257235077) (lf 117108257235077)) (lf 11879702697) (lf 50033081278475) (lf 7449976939))) (node (node (node (lf 11208302727) (lf 8389566517) (lf 11208302727) (lf 11208302727)) (node (lf 51131384569883) (lf 3178821) (lf 51131384569883) (lf 51131384569883)) (lf 31339638497305) (lf 7852499029)) (node (node (lf 11476770955) (lf 14020088513050675347516) (lf 11476770955) (lf 11476770955)) (node (lf 99517145063557) (lf 3514795) (lf 99517145063557) (lf 99517145063557)) (lf 96114251527134608856891422) (lf 53332555767885)) (node (node (lf 113811198713999) (lf 3293443) (lf 113811198713999) (lf 113811198713999)) (node (lf 12550758539) (lf 3359103) (lf 12550758539) (lf 12550758539)) (lf 1026937276964839556) (lf 193520556818524)) (node (node (lf 47830836371463) (lf 3408159) (lf 47830836371463) (lf 47830836371463)) (lf 132504104607913) (lf 42336231399437) (lf 15772246187))) (node (node (node (lf 13745036271621) (lf 8523800679) (lf 13745036271621) (lf 13745036271621)) (node (lf 990878240020267148) (lf 3539273) (lf 990878240020267148) (lf 990878240020267148)) (lf 833265998702641304) (lf 9003002018649834291348)) (node (node (lf 42333143932933) (lf 69827243663423) (lf 42333143932933) (lf 42333143932933)) (node (lf 56628540137479) (lf 3457387) (lf 56628540137479) (lf 56628540137479)) (lf 140200551833759) (lf 139103322218653)) (node (node (lf 1224988445433233416) (lf 3178761) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 34637770743847) (lf 1687630) (lf 34637770743847) (lf 34637770743847)) (lf 127008023060679) (lf 1892581)) (node (node (lf 1253401) (lf 3424553) (lf 1253401) (lf 1253401)) (lf 7852204085) (lf 121509793800333) (lf 62129856897103))))) (node (node (node (node (node (lf 90119) (lf 69826438324303) (lf 90119) (lf 90119)) (node (lf 10330428896601853558792) (lf 3260715) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 7852171301) (lf 990904631520952460)) (node (node (lf 40134925950981) (lf 7986667575) (lf 40134925950981) (lf 40134925950981)) (node (lf 1302559) (lf 3342667) (lf 1302559) (lf 1302559)) (lf 8254890043) (lf 7986667591)) (node (node (lf 9731940491) (lf 69826438225983) (lf 9731940491) (lf 9731940491)) (node (lf 96218610196615) (lf 3244399) (lf 96218610196615) (lf 96218610196615)) (lf 9371810785588751483038) (lf 1135030266232471756)) (node (node (lf 149534722326536) (lf 3178765) (lf 149534722326536) (lf 149534722326536)) (lf 61027123585039) (lf 127007486173319) (lf 7852630117))) (node (node (node (lf 4630814725) (lf 132507191861423) (lf 4630814725) (lf 4630814725)) (node (lf 7969822186296669536392) (lf 3506485) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 4228309015) (lf 12322920488879339945998)) (node (node (lf 92919001325701) (lf 2056315) (lf 92919001325701) (lf 92919001325701)) (node (lf 86441664369572064459407374) (lf 3293523) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 68723839311931) (lf 123709622509721)) (node (node (lf 1171471) (lf 9445881521099197104318) (lf 1171471) (lf 1171471)) (node (lf 10920724715757726105608) (lf 3211639) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 140750441922736) (lf 52232909873183)) (node (node (lf 29139004465157) (lf 3227925) (lf 29139004465157) (lf 29139004465157)) (lf 131404458746027) (lf 972888033719779464) (lf 7986798631))) (node (node (node (lf 2617319431) (lf 24696987758) (lf 2617319431) (lf 2617319431)) (node (lf 102815008792731) (lf 3277119) (lf 102815008792731) (lf 102815008792731)) (lf 9076653869361651826838) (lf 1071978770998050958)) (node (node (lf 2885787659) (lf 2072701) (lf 2885787659) (lf 2885787659)) (node (lf 1351717) (lf 3195229) (lf 1351717) (lf 1351717)) (lf 35738356146207) (lf 8255135819)) (node (node (lf 43433863667727) (lf 9482770506746634698944) (lf 43433863667727) (lf 43433863667727)) (node (lf 1400875) (lf 3244411) (lf 1400875) (lf 1400875)) (lf 112713432342661) (lf 140202699579599)) (node (node (lf 117110136283269) (lf 3195163) (lf 117110136283269) (lf 117110136283269)) (lf 97318524493969) (lf 12175328519692063694858) (lf 7449960523))) (node (node (node (lf 11208417415) (lf 68727329300533) (lf 11208417415) (lf 11208417415)) (node (lf 10478020865789331144716) (lf 3162439) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 4362543129) (lf 12544308438262509764628)) (node (node (lf 11476885643) (lf 141304224719069) (lf 11476885643) (lf 11476885643)) (node (lf 1026919682362613892) (lf 3260771) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 106115691372719) (lf 68725987057693)) (node (node (lf 113810124955783) (lf 3424517) (lf 113810124955783) (lf 113810124955783)) (node (lf 11879669925) (lf 3506559) (lf 11879669925) (lf 11879669925)) (lf 47833655336967) (lf 141302345490649)) (node (node (lf 87421443301511) (lf 3178789) (lf 87421443301511) (lf 87421443301511)) (lf 483381) (lf 59928551661581) (lf 68727060930661)))) (node (node (node (node (lf 1138823) (lf 69826438291503) (lf 1138823) (lf 1138823)) (node (lf 1261038683667218440) (lf 3408175) (lf 1261038683667218440) (lf 1261038683667218440)) (lf 12416622741) (lf 61028197556295)) (node (node (lf 40134926082057) (lf 140204310192311) (lf 40134926082057) (lf 40134926082057)) (node (lf 34636696870927) (lf 3457357) (lf 34636696870927) (lf 34636696870927)) (lf 3959775259) (lf 14967054551)) (node (node (lf 13758472331) (lf 14093884496544365527102) (lf 13758472331) (lf 13758472331)) (node (lf 127004935774343) (lf 3408241) (lf 127004935774343) (lf 127004935774343)) (lf 1441187619047702584) (lf 1135028616360984732)) (node (node (lf 792713258540826760) (lf 3211535) (lf 792713258540826760) (lf 792713258540826760)) (lf 11142328850567594852366) (lf 40136939708425) (lf 7852564517))) (node (node (node (lf 11074084997) (lf 140203773452495) (lf 11074084997) (lf 11074084997)) (node (lf 17044376608779) (lf 3473719) (lf 17044376608779) (lf 17044376608779)) (lf 7986405399) (lf 131405532717255)) (node (node (lf 110511187435657) (lf 68727732002907) (lf 110511187435657) (lf 110511187435657)) (node (lf 105014032031887) (lf 3473749) (lf 105014032031887) (lf 105014032031887)) (lf 68723839311901) (lf 119311307448473)) (node (node (lf 17043571204103) (lf 141304359002337) (lf 17043571204103) (lf 17043571204103)) (node (lf 101716168335525) (lf 3309943) (lf 101716168335525) (lf 101716168335525)) (lf 55530505183301) (lf 69825364418591)) (node (node (lf 10182981046451145187332) (lf 3162391) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 131403384938639) (lf 50033081294923) (lf 16040911047))) (node (node (node (lf 4764852231) (lf 16175186096) (lf 4764852231) (lf 4764852231)) (node (lf 102265051635850) (lf 3375425) (lf 102265051635850) (lf 102265051635850)) (lf 4362543159) (lf 745557)) (node (node (lf 5033287691) (lf 68727732019261) (lf 5033287691) (lf 5033287691)) (node (lf 1315079681179164676) (lf 3293535) (lf 1315079681179164676) (lf 1315079681179164676)) (lf 69823216705583) (lf 1810525)) (node (node (lf 96216999387275) (lf 3187075) (lf 96216999387275) (lf 96216999387275)) (node (lf 1342104577880973322) (lf 3375485) (lf 1342104577880973322) (lf 1342104577880973322)) (lf 125908377247941) (lf 1144037465621446862)) (node (node (lf 17044108140551) (lf 3375389) (lf 17044108140551) (lf 17044108140551)) (lf 12953460905) (lf 129206509461643) (lf 7181262891))) (node (node (node (lf 1122313) (lf 139104664330421) (lf 1122313) (lf 1122313)) (node (lf 85837127663780156267462668) (lf 3293511) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 101717107875993) (lf 14564368533)) (node (node (lf 1155085) (lf 139105000128732) (lf 1155085) (lf 1155085)) (node (lf 56628003282983) (lf 3424613) (lf 56628003282983) (lf 56628003282983)) (lf 140200686117039) (lf 68725718491165)) (node (node (lf 7600770206283894702214) (lf 3514795) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 96768433094796) (lf 1277980) (lf 96768433094796) (lf 96768433094796)) (lf 12027664488512367419398) (lf 140752589668572)) (node (node (lf 118207768879239) (lf 3162407) (lf 118207768879239) (lf 118207768879239)) (lf 1532085) (lf 12249124496039062568972) (lf 13429734148749317144652)))) (node (node (node (node (lf 1409359877) (lf 140203907735787) (lf 1409359877) (lf 1409359877)) (node (lf 119307280507029) (lf 3522863) (lf 119307280507029) (lf 119307280507029)) (lf 16443154581) (lf 61028197556239)) (node (node (lf 92918464454791) (lf 135805122822326) (lf 92918464454791) (lf 92918464454791)) (node (lf 52228882882575) (lf 3408207) (lf 52228882882575) (lf 52228882882575)) (lf 12819325099) (lf 14967038151)) (node (node (lf 10537279629) (lf 141304358985951) (lf 10537279629) (lf 10537279629)) (node (lf 819750800968704134) (lf 3506545) (lf 819750800968704134) (lf 819750800968704134)) (lf 175926223028280) (lf 53332690034719)) (node (node (lf 96766755192968) (lf 3375377) (lf 96766755192968) (lf 96766755192968)) (lf 97318524510351) (lf 1477220814650114056) (lf 16443547813))) (node (node (node (lf 13221601413) (lf 9372026984762366017742) (lf 13221601413) (lf 13221601413)) (node (lf 50031738724379) (lf 3506491) (lf 50031738724379) (lf 50031738724379)) (lf 12416639127) (lf 131405532717199)) (node (node (lf 7379382255801213173892) (lf 13946306040904549089338) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 122606218043535) (lf 3424599) (lf 122606218043535) (lf 122606218043535)) (lf 11658900734477227950108) (lf 977398781112287384)) (node (node (lf 43432789811215) (lf 141304358772929) (lf 43432789811215) (lf 43432789811215)) (node (lf 101716705222821) (lf 3424633) (lf 101716705222821) (lf 101716705222821)) (lf 55530236715013) (lf 105785658228184424664186910)) (node (node (lf 99516339658901) (lf 3293463) (lf 99516339658901) (lf 99516339658901)) (lf 8781505959783715651726) (lf 50032947060747) (lf 15503777959))) (node (node (node (lf 79187223900077411688054791) (lf 2007157) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 33537051025429) (lf 3506497) (lf 33537051025429) (lf 33537051025429)) (lf 35737953542185) (lf 1753300)) (node (node (lf 80396297311661228071944203) (lf 68727329235005) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 12148088997) (lf 3440993) (lf 12148088997) (lf 12148088997)) (lf 69823216672799) (lf 68725718605901)) (node (node (lf 113809185431687) (lf 3252619) (lf 113809185431687) (lf 113809185431687)) (node (lf 12550791339) (lf 3473789) (lf 12550791339) (lf 12550791339)) (lf 954875284611965060) (lf 1843297)) (node (node (lf 47830433718279) (lf 3490077) (lf 47830433718279) (lf 47830433718279)) (lf 16174817457) (lf 1679437) (lf 16040943787))) (node (node (node (lf 22541666164743) (lf 138554908508340) (lf 22541666164743) (lf 22541666164743)) (node (lf 121506572230797) (lf 3424585) (lf 121506572230797) (lf 121506572230797)) (lf 106115288604825) (lf 16443416773)) (node (node (lf 15944059559941) (lf 69827243728991) (lf 15944059559941) (lf 15944059559941)) (node (lf 30239724199943) (lf 3539303) (lf 30239724199943) (lf 30239724199943)) (lf 140200551866527) (lf 123709890928797)) (node (node (lf 7600842271574514024582) (lf 3424519) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11409850508) (lf 1572928) (lf 11409850508) (lf 11409850508)) (lf 118211393167559) (lf 876645)) (node (node (lf 963857191877664902) (lf 3309863) (lf 963857191877664902) (lf 963857191877664902)) (lf 4094107701) (lf 121509793849541) (lf 62129856929871)))) (node (node (node (node (lf 2483134469) (lf 132507192058063) (lf 2483134469) (lf 2483134469)) (node (lf 119309428007061) (lf 3277107) (lf 119309428007061) (lf 119309428007061)) (lf 3825655847) (lf 61029271330831)) (node (node (lf 110512261111943) (lf 206716105818168) (lf 110512261111943) (lf 110512261111943)) (node (lf 10551960965571011592206) (lf 3162451) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 16845856939) (lf 14430036119)) (node (node (lf 112710479093893) (lf 140204578824383) (lf 112710479093893) (lf 112710479093893)) (node (lf 1384489) (lf 3277173) (lf 1384489) (lf 1384489)) (lf 141300197695665) (lf 69825498701903)) (node (node (lf 29139004497941) (lf 3490065) (lf 29139004497941) (lf 29139004497941)) (lf 105015105904807) (lf 110514274869385) (lf 7986864231))) (node (node (node (lf 7231862348606289805445) (lf 202317723713644) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 50031738707979) (lf 3309885) (lf 50031738707979) (lf 50031738707979)) (lf 16577454263) (lf 131406606491791)) (node (node (lf 7379454317793767399556) (lf 139654890217706) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 999903581552459926) (lf 3391835) (lf 999903581552459926) (lf 999903581552459926)) (lf 69823350956091) (lf 6241869851)) (node (node (lf 43433863536651) (lf 141303419248833) (lf 43433863536651) (lf 43433863536651)) (node (lf 828759099802173604) (lf 3539321) (lf 828759099802173604) (lf 828759099802173604)) (lf 11953940565910847266820) (lf 123710025162911)) (node (node (lf 117110136316053) (lf 3424537) (lf 117110136316053) (lf 117110136316053)) (lf 12953460911) (lf 58829174300683) (lf 8255283307))) (node (node (node (lf 13355786375) (lf 7852564565) (lf 13355786375) (lf 13355786375)) (node (lf 33537050976269) (lf 3195205) (lf 33537050976269) (lf 33537050976269)) (lf 3825639465) (lf 6241820693)) (node (node (lf 13624254603) (lf 14020088513050675216444) (lf 13624254603) (lf 13624254603)) (node (lf 125906229469349) (lf 3539297) (lf 125906229469349) (lf 125906229469349)) (lf 96114251522628260181950494) (lf 68725987057749)) (node (node (lf 96217938911371) (lf 3318163) (lf 96217938911371) (lf 96217938911371)) (node (lf 15772115115) (lf 3383707) (lf 15772115115) (lf 15772115115)) (lf 1630279) (lf 193520556818524)) (node (node (lf 47832447049751) (lf 3440927) (lf 47832447049751) (lf 47832447049751)) (lf 132503030800529) (lf 51132458688525) (lf 1126030764498567338))) (node (node (node (lf 22541129293829) (lf 8523800663) (lf 22541129293829) (lf 22541129293829)) (node (lf 120956816408724) (lf 3162443) (lf 120956816408724) (lf 120956816408724)) (lf 1531963) (lf 1761367)) (node (node (lf 9887580933094851559428) (lf 69827243532351) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 10846928735012546469894) (lf 3506539) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 140200551768223) (lf 139103053717709)) (node (node (lf 1224988445433233416) (lf 3211529) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 61026049810471) (lf 1835104) (lf 61026049810471) (lf 61026049810471)) (lf 118210990497927) (lf 1925349)) (node (node (lf 13745439023113) (lf 3457321) (lf 13745439023113) (lf 13745439023113)) (lf 4094074917) (lf 120960038027460) (lf 62129856897071))))) (node (node (node (node (node (lf 141837671120900) (lf 69826438324271) (lf 141837671120900) (lf 141837671120900)) (node (lf 1261021641035644936) (lf 3309867) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 7852171285) (lf 120960037978252)) (node (node (lf 22541666230281) (lf 13798732086115580952630) (lf 22541666230281) (lf 22541666230281)) (node (lf 17044242358287) (lf 3375437) (lf 17044242358287) (lf 17044242358287)) (lf 4228341803) (lf 5839052823)) (node (node (lf 112709673787531) (lf 14093884496544902529118) (lf 112709673787531) (lf 112709673787531)) (node (lf 127005338443943) (lf 3260783) (lf 127005338443943) (lf 127005338443943)) (lf 9371806279240076607646) (lf 1008927826794610844)) (node (node (lf 79724190736521) (lf 3244301) (lf 79724190736521) (lf 79724190736521)) (lf 11142112669538808283150) (lf 1035945575462789254) (lf 7315693637))) (node (node (node (lf 78582687194285503361908741) (lf 140203773485263) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 972878684850667656) (lf 3522869) (lf 972878684850667656) (lf 972878684850667656)) (lf 7986470967) (lf 12322920488879339913230)) (node (node (lf 110511187370117) (lf 69827377979499) (lf 110511187370117) (lf 110511187370117)) (node (lf 87421577519247) (lf 3342675) (lf 87421577519247) (lf 87421577519247)) (lf 68723570860061) (lf 119311441666201)) (node (node (lf 17043571204107) (lf 9445881518900173848766) (lf 17043571204107) (lf 17043571204107)) (node (lf 1333096278779019272) (lf 3228023) (lf 1333096278779019272) (lf 1333096278779019272)) (lf 140750441873584) (lf 69825364451359)) (node (node (lf 46731190509573) (lf 3277077) (lf 46731190509573) (lf 46731190509573)) (lf 131403384971407) (lf 118760746303624) (lf 6912794663))) (node (node (node (lf 4764803079) (lf 24696987756) (lf 4764803079) (lf 4764803079)) (node (lf 102814874558603) (lf 3309887) (lf 102814874558603) (lf 102814874558603)) (lf 1515577) (lf 1071978770998018190)) (node (node (lf 5033271307) (lf 68727732084845) (lf 5033271307) (lf 5033271307)) (node (lf 29139809902597) (lf 3293533) (lf 29139809902597) (lf 29139809902597)) (lf 69823350956079) (lf 6107521051)) (node (node (lf 81605370723237347941498886) (lf 1157564758318907584) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 32438747488267) (lf 3277179) (lf 32438747488267) (lf 32438747488267)) (lf 125908377215173) (lf 122609976598687)) (node (node (lf 954862087250813060) (lf 3244315) (lf 954862087250813060) (lf 954862087250813060)) (lf 132503030849705) (lf 129206509478091) (lf 7449960491))) (node (node (node (lf 13355901063) (lf 13724936101521842143284) (lf 13355901063) (lf 13355901063)) (node (lf 10478164980977407000588) (lf 3211591) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 3825541145) (lf 14832836821)) (node (node (lf 13624369291) (lf 140754468946164) (lf 13624369291) (lf 13624369291)) (node (lf 1368103) (lf 3309923) (lf 1368103) (lf 1368103)) (lf 106115691372703) (lf 68725718556749)) (node (node (lf 113811198697607) (lf 3449251) (lf 113811198697607) (lf 113811198697607)) (node (lf 11879669901) (lf 3539327) (lf 11879669901) (lf 11879669901)) (lf 56629748359175) (lf 141302345474265)) (node (node (lf 100615985504407) (lf 3260709) (lf 100615985504407) (lf 100615985504407)) (lf 483383) (lf 59929625468941) (lf 62129722662989)))) (node (node (node (node (lf 9262121092) (lf 61029808201775) (lf 9262121092) (lf 9262121092)) (node (lf 1261038683667202056) (lf 3440943) (lf 1261038683667202056) (lf 1261038683667202056)) (lf 16443187381) (lf 43435743043599)) (node (node (lf 79790579942186610048679940) (lf 139654554501334) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 52228882915343) (lf 3490125) (lf 52228882915343) (lf 52228882915343)) (lf 8254873643) (lf 14564384967)) (node (node (lf 86321394720901) (lf 14093884494345342271550) (lf 86321394720901) (lf 86321394720901)) (node (lf 100617059360903) (lf 3441009) (lf 100617059360903) (lf 100617059360903)) (lf 1441187619047702584) (lf 1826911)) (node (node (lf 79724123619464) (lf 3244303) (lf 79724123619464) (lf 79724123619464)) (lf 11142328850567594819598) (lf 180324806475844) (lf 6778560549))) (node (node (node (lf 13221568645) (lf 140203773452463) (lf 13221568645) (lf 13221568645)) (node (lf 32437673631771) (lf 3506487) (lf 32437673631771) (lf 32437673631771)) (lf 93696104730989123407757334) (lf 113813078204559)) (node (node (lf 110512261177481) (lf 68727731871803) (lf 110512261177481) (lf 110512261177481)) (node (lf 122606218076303) (lf 3490133) (lf 122606218076303) (lf 122606218076303)) (lf 68723570810909) (lf 123709622395033)) (node (node (lf 25839664226311) (lf 141304359002305) (lf 25839664226311) (lf 25839664226311)) (node (lf 92919941079177) (lf 3342711) (lf 92919941079177) (lf 92919941079177)) (lf 42336097181701) (lf 69825364353055)) (node (node (lf 10182981059645284720644) (lf 3211543) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 7010555477762724118670) (lf 58829174317131) (lf 16040911015))) (node (node (node (lf 2617434119) (lf 140753663541424) (lf 2617434119) (lf 2617434119)) (node (lf 102265185853578) (lf 3408193) (lf 102265185853578) (lf 102265185853578)) (lf 31339772715033) (lf 745559)) (node (node (lf 2885902347) (lf 68727731888189) (lf 2885902347) (lf 2885902347)) (node (lf 1315106070263562277) (lf 3318163) (lf 1315106070263562277) (lf 1315106070263562277)) (lf 69823216705567) (lf 53332555817037)) (node (node (lf 113809185431691) (lf 3195139) (lf 113809185431691) (lf 113809185431691)) (node (lf 1342130966965370923) (lf 3391869) (lf 1342130966965370923) (lf 1342130966965370923)) (lf 117111747289221) (lf 1008928926440472734)) (node (node (lf 30238650343447) (lf 3391773) (lf 30238650343447) (lf 30238650343447)) (lf 11879653521) (lf 128656686547147) (lf 109412288176133265261412394))) (node (node (node (lf 13745036271623) (lf 134705544077493) (lf 13745036271623) (lf 13745036271623)) (node (lf 10478164998020038557708) (lf 3342663) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 106115288703145) (lf 14832804037)) (node (node (lf 15944059559947) (lf 140754468896988) (lf 15944059559947) (lf 15944059559947)) (node (lf 30239321546759) (lf 3539301) (lf 30239321546759) (lf 30239321546759)) (lf 140200686117023) (lf 105181121517887267174711324)) (node (node (lf 7600842263877932630150) (lf 3547567) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11812552868) (lf 1294366) (lf 11812552868) (lf 11812552868)) (lf 12027736546106405347334) (lf 140752589668568)) (node (node (lf 118209782161559) (lf 3211559) (lf 118209782161559) (lf 118209782161559)) (lf 1532087) (lf 12249124504285601153036) (lf 13429788191944845590604)))) (node (node (node (node (lf 2483101701) (lf 132507192090831) (lf 2483101701) (lf 2483101701)) (node (lf 101715094462601) (lf 3162419) (lf 101715094462601) (lf 101715094462601)) (lf 1098979476296204436) (lf 61029271330887)) (node (node (lf 110510650499207) (lf 7986913337) (lf 110510650499207) (lf 110510650499207)) (node (lf 52231030431767) (lf 3457359) (lf 52231030431767) (lf 52231030431767)) (lf 12819325083) (lf 16577716439)) (node (node (lf 112710479126669) (lf 141304358985919) (lf 112710479126669) (lf 112710479126669)) (node (lf 1035923583082487942) (lf 3539313) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 175926223011896) (lf 53332690001999)) (node (node (lf 96766755176584) (lf 3408145) (lf 96766755176584) (lf 96766755176584)) (lf 105015240155303) (lf 180324806475784) (lf 15369543845))) (node (node (node (lf 11074183301) (lf 9372026984762366017710) (lf 11074183301) (lf 11074183301)) (node (lf 32437673615371) (lf 3522875) (lf 32437673615371) (lf 32437673615371)) (lf 16577405111) (lf 131406606491847)) (node (node (lf 7379454313395251101828) (lf 140204713140459) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 122608365592727) (lf 3490135) (lf 122608365592727) (lf 122608365592727)) (lf 1564735) (lf 6376104027)) (node (node (lf 43433863553039) (lf 141304224686305) (lf 43433863553039) (lf 43433863553039)) (node (lf 97318121808009) (lf 3449251) (lf 97318121808009) (lf 97318121808009)) (lf 55531042086981) (lf 105785658223678075989245982)) (node (node (lf 117108525703317) (lf 3326231) (lf 117108525703317) (lf 117108525703317)) (lf 8781505959783715618958) (lf 58829040082955) (lf 1108016365720617126))) (node (node (node (lf 9597689991) (lf 8389566565) (lf 9597689991) (lf 9597689991)) (node (lf 33537051025421) (lf 3522881) (lf 33537051025421) (lf 33537051025421)) (lf 35737953542169) (lf 1744981)) (node (node (lf 9597722763) (lf 68726792364093) (lf 9597722763) (lf 9597722763)) (node (lf 11342749829) (lf 3473761) (lf 11342749829) (lf 11342749829)) (lf 69823216607263) (lf 51133398229021)) (node (node (lf 96217938927759) (lf 3260675) (lf 96217938927759) (lf 96217938927759)) (node (lf 11745452171) (lf 3506557) (lf 11745452171) (lf 11745452171)) (lf 1026932878649892996) (lf 193520556818524)) (node (node (lf 47832447000599) (lf 3522845) (lf 47832447000599) (lf 47832447000599)) (lf 16174686353) (lf 51132458688581) (lf 16846250187))) (node (node (node (lf 40133852209159) (lf 134705476960436) (lf 40133852209159) (lf 40133852209159)) (node (lf 121506572181645) (lf 3457353) (lf 121506572181645) (lf 121506572181645)) (lf 864792845495992488) (lf 14295802005)) (node (node (lf 42332338626565) (lf 69827243728959) (lf 42332338626565) (lf 42332338626565)) (node (lf 56628540203047) (lf 3359083) (lf 56628540203047) (lf 56628540203047)) (lf 105015642808479) (lf 139103322218701)) (node (node (lf 1187857) (lf 3457287) (lf 1187857) (lf 1187857)) (node (lf 11812503692) (lf 1638472) (lf 11812503692) (lf 11812503692)) (lf 127007486189767) (lf 876647)) (node (node (lf 963870386017198214) (lf 3326247) (lf 963870386017198214) (lf 963870386017198214)) (lf 3825639461) (lf 112713566560397) (lf 62129856929839)))) (node (node (node (node (lf 4630618117) (lf 132507192058031) (lf 4630618117) (lf 4630618117)) (node (lf 828746454143238280) (lf 3309875) (lf 828746454143238280) (lf 828746454143238280)) (lf 3825655831) (lf 12322920488879339946054)) (node (node (lf 84122371432581) (lf 206716105818168) (lf 84122371432581) (lf 84122371432581)) (node (lf 10551960982613777399830) (lf 3195219) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 16845856923) (lf 16577650839)) (node (node (lf 13758472325) (lf 9445881521099734106334) (lf 13758472325) (lf 13758472325)) (node (lf 10920724715757726105608) (lf 3309941) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 106115624272048) (lf 53332689936415)) (node (node (lf 46731190542357) (lf 3522833) (lf 46731190542357) (lf 46731190542357)) (lf 96218744414351) (lf 119310502109321) (lf 7449927751))) (node (node (node (lf 1105927) (lf 202317723713644) (lf 1105927) (lf 1105927)) (node (lf 10404369013426366930954) (lf 3326269) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 12282290327) (lf 1071978770998051014)) (node (node (lf 1138699) (lf 139654890217658) (lf 1138699) (lf 1138699)) (node (lf 999903581552459918) (lf 3473755) (lf 999903581552459918) (lf 999903581552459918)) (lf 35738356211759) (lf 6376087627)) (node (node (lf 25840603750407) (lf 1157564759124345056) (lf 25840603750407) (lf 25840603750407)) (node (lf 792726454291169416) (lf 3187075) (lf 792726454291169416) (lf 792726454291169416)) (lf 11953940565911115702276) (lf 140202833862863)) (node (node (lf 99516339626117) (lf 3473689) (lf 99516339626117) (lf 99516339626117)) (lf 11879702673) (lf 58829979607051) (lf 7315742795))) (node (node (node (lf 10134610055) (lf 7852564533) (lf 10134610055) (lf 10134610055)) (node (lf 51129237020685) (lf 3260741) (lf 51129237020685) (lf 51129237020685)) (lf 3825639449) (lf 7852433477)) (node (node (lf 10403045515) (lf 14020088513050138345532) (lf 10403045515) (lf 10403045515)) (node (lf 12148056197) (lf 3162467) (lf 12148056197) (lf 12148056197)) (lf 106115691405487) (lf 53332555767837)) (node (node (lf 113810124955787) (lf 3326211) (lf 113810124955787) (lf 113810124955787)) (node (lf 15771984011) (lf 3408255) (lf 15771984011) (lf 15771984011)) (lf 47834058006599) (lf 23623114846)) (node (node (lf 10256632915856673923078) (lf 3473695) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 132504104607889) (lf 59928551710733) (lf 68727060930667))) (node (node (node (lf 40133315338245) (lf 8523800631) (lf 40133315338245) (lf 40133315338245)) (node (lf 120956816408716) (lf 3244363) (lf 120956816408716) (lf 120956816408716)) (lf 4228358203) (lf 6376054855)) (node (node (lf 9887797105876965343236) (lf 69826975227999) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 10847144912192706764806) (lf 3178861) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 7084410014100092207262) (lf 121510330736797)) (node (node (lf 1224988445433233416) (lf 3326217) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 34637770711055) (lf 1966192) (lf 34637770711055) (lf 34637770711055)) (lf 127007083520135) (lf 1925351)) (node (node (lf 31337759301653) (lf 3506473) (lf 31337759301653) (lf 31337759301653)) (lf 4094074901) (lf 990904631520952460) (lf 69826572574799))))))
set_option maxRecDepth 524288 in
private def p700462 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x19842b18ca69a832f945bf4d25903e20643c082d91a4a0cf269dcb7d17022dac36683f9088e006c0cc8b6d035626844a68a171a761bfc32a876115ae2b644b5896d1336295422683e9094a144c69fc4b7097612f45b78b8303d21d24160821f024a01b40c14d3d80e6165c02681829a770fe400d81ab1342253450b894b16da2df45c08b6b0d9a111c0cc80ed16f203c4003803f1a7611345b783e909761d842528c7c9a7734e433387049a7308a4052800f048609e269bc4b9097a2dcc65d8b829a6b2dd42318b709a671dcc4094d3198722932697c1831a5b32143ae4ca7994e06ba695c5c70c0134a667289949a4f0fa44b08a209a4b0e841b84d23853e0a8402480071296253c4a68951134226bc0d7864b03c1348634686990449347e64f81ae9a3b2b4468dcb5d1525346600389851a2f2cfc4a54b9f835e26844a6894b135a285c54e800707d212ec5cf8ce70a25344e5ae8a4c973f12ec6898b9f0ca1345634181e09a271c6c0ed829e9a231d84687cc2d1085343661687609a1725ac58888469a131ffc4224cf999f2024c0cb4d0396ea11946814d0786b22dca682c64116f5340e5b48b6b03322dd4223846318422dc405582290cce1a4c32a4c238126308a0a8c151001d319e04a8c669a0330e45684cff9966144a5cec96d15b21d82491c923124a1eac5ce4cfd871e210c67dca0b16ba2c2a67cc193032e052c6114cf78f4e0bfa5d0cba116f533d60c1838d19e731a44ca4cf190a62dfa677c84b16fd33b659d89c195b62702675c1d1188a14424e5cacf139533a609a818299cf2934672cb5d13b1338e11d8bf499c325cc4ca4cb9847e32e43284cdf96e20c0c5b94cdd8eb22b4456a897312ce27644de8cc499b71fc4410862516f533662f2859899af0bac1c3495392a6001a66ac18319a7311c28644e989c613a41f84bc5871a2f141c34cd185aa0dda667c93910a53336412884e99971ef445a4cc9800e08fc65bccb712a5331e40b881d0f01321e643875e998b073c151841b0419330e51c84b499832ca455041d583aa083265fcc590ec132f6046820c98df206c6374cbb9046213a65ccaa1196f2ca44e34cb58a2a32ce626876099631d74657cc4d0a2932b656d8a549957285c1f44ca989222372653c9a7194b2efc00349e192da2782651c745104218fa650c4c103b20a8a64fc65113422cfc54e4c9d844210d41144c9b903e20643c04c9981622dc2564cb431591325e6238512992b145c649cc49108d32460e5820c991f23c43a64c8d8a26322e623818299131d84643c183190b2b5c641cb13133532060c18c7f8a2e311e623899a98fb2b742898c7b92de295a63cc07505d6083463bc327137e27f658989fc98eb31743b04c73929a2a743284c7190b60fa25e7cad9179e237a637c8150f0131b64b98b5b121931ae1c68ad118d32d745054c678142003a632c3e918c7271c630cb291435317e329870498bb30b44234c5b96262c4262cc20d18af310456a4c5596f620845bf4c53880e2382628c511189f1d6c626ca5518972b6c56c4c499622311e5898a52988b0834621ca5118832cdc4de425384a62db4115819901da09e261fc73b1246249c3e888c0987b2c5c61dc327140325bc5004c3996ba2d6a0d1c8ab0d9208fc4e3895514362a841f481a30ca130de3528222986b2d445a74c3381462dda618c847185f1d5c616cb1116262b5a615c923170530a6387871d057e05645bd4c278cce309634686549847027c0074c21888e118c60e821e983f2d3c5a88a4e983b02ac5b84c1b8ac6164260cc4b709922dbc0ab82c0982f15142d44c15895a144a609c655180e1bd45c084ad16d9304616b8376981f0c0c1f84c0d8e7e20cc0ad864697e71fc43ff8bf30769302e0fe859897f713cc5fd4c099716174c07483b8980f1bcc32a4c058e7e20cc4924c0397e20b4c50b8c01967e27925ffc1cb033207f45fec21f16d52fee27c83f097f312ec2864bf78336067c5e04bf58a5e14ac5e0c007178219425f9c15b16f52fc625484a307d12fbe0a9814d001d2fb6092815b05421cbc5bd4beb868e04e41c64be9810e2f9e5b88be587a2214a5f1c3dd10a520be414882f0f012f8642b88a297bf16a42d385430a8a1e042bf800e97bb2eb42d485a70ed2150434a865497b723844518bdb169d2aae33289d1166e2aaa5edcb5116652f663d6878089db13b45b94bd795a62f565a88a8897a7056c0c84bd193aa2f3e56d8b56979b213c5bf4bcb95ce1de25e4c6e517562e9454e8b3f16312f1e1c3838d13de2f163d082fe9787001c4ae895a97832a8c5dfcb0912ad2ef643c891f923e2e0a5ddc46908de0fc25dcc81916e52ede5698bb596a2273a5d9c9d916ba2b425d8c82317052ebe2d385a90a82150c32a857b0a8a15f43c0800f0b9603aa5d6c6a30d5219525d5c6d30dbe19425d4c6e50ec12e9e3ce842d0d12194454f8aa312a225645928ae5110e1fcc3bc4ba58cb6219a5d1c10506ae0dc25d0c5c70c052e7e25d871504760a7c150804903c12e7622181e911292e6e33c841510ed0c1e5b8830716e52e662a2863f172f17240074b958e221c5c3284b938aea151c32a4b9196e20b641bb4b8f8a86181a5c6c7f50ff61de25c5c0e30ba52e261ba8377072a0d8a5c3c63f0c8e038c2e84421914622642108886970b16642c780470ae5) (ReplayFast.packedGroup 6 0x2e562d685b117e92e3617387b6962313842914a9d849a0aea53ec193032e052c63349ad8dfa19524d2c72109920a824aac46516e9249e04d80a7001d18164ae89a8843f2dd4232821e850315cc0038a671686253a10fc6051b362df45ba8d6319b20fe42238253003606645b58bb116fe249c5b7828104be09740778cff0452087c20d8693173e195c32a428196de0fe4129801b033203b45b681ab134226944a68955135a285c51d8d4b14fa350c00280bf1b5227644b98a4d15a22c2c2898761050236ac25a88d7108d29f60608d42924f358c5d886051b36336400d819901da0a0c5b6825f04ba03bc6078199088e2dac5ba8b7f16fa0fe4231844d16e21d845688ad315aa2b5c56c897312c6259c4b5896d15262d3c59a899b162229540c1851319a22dcc493864b0cae198c53e83e9143a25644ab800700e6352253ec46316e20eec25b844d07f212f42458b8311ba304453e894d12f62a74007803f1a7e024254ec3bb06ae05741b883b505b220ba53ecb231aed249e5ba846316e211340cc8b7d16f20fe40d789a1129a252c50b8a7d153a2b7c591800707d2011c25e892716f62e5442386210c4e1f145c685c30f0a193c6bb492782d2249a668c4c709720fa450b8a19129a25444d08b25035e192c3318d76981f358c076819919b218141418b6d01de097412f8b7d1b362de400d81790ec22b544b38a7516ea0fe45be8cb30a26106c6d08b73088e118c5b883bb19a22dec098800712ae256450e83e908fa0d0c1a082d5181d33465ba846316e22dcc20d81250332111c5b5828507f21824493894d134206bc32b866119a20fa450c8951131a052402685911a932ddc6a4865499a30eec25b84bd170620cc6688d3a924f0eec25b894b142e001c1f4803f097a2e0c3a58833124e34ec1da83b705aa0d5c1ac87b3001e1e042a8803c97632dd45be8cd91762358a6d5c47d049d36a614d82a1083e34526d3c133026a36a269bc08b03052ec6076819905062db4077825d04be0fe400d8d370ec22b5c56c896b12da266c52a81830a26106c6d5800712ae256450e83e9176212e46d38b729b5701c45f34d3787f2006c3b08ad912da2954289841b1b422dcc1e08ccd16f604c4003895712b2287469b83e89b532dec5b988251b4f0f044274a21944219444b08aa68c0b2dd45be8cd91b3611943024da5943a0fa26d1c0070292253c5a1898c9b4304bc25c8d969a4b0f446924d67878e32ea302c06d16f22dd41fc8b6b0c0a2dbc2318b71013202c40528b77001e02fc6a1825f04ba33fc20d8d669a870fe46a14d699a520a6a6a1c01b020235a40d54d35972e2dea302cb6b003606640768d35013202940078d7316da097c5b58099014a003c05f80b116ee01b41fc876115aa259c53a8d430b322dec29485c90c0935e61e883571032207c6bc4b978c0e180c0178b969b3f04c42b181830b2236766a889989b37358c66c80ed01f235d26ccc9271705365e5df83e89ac72dd42328d6297a70f145e94d95993e06c26c9c249094105460a581509b2320ac5b949e392de278a4afc00712c2257a416c82d1705363e4a88a669b1b1ebc3c04d8b89ee0fc26c4c3e90ef228746c3cb0915c936161ee8ba31032207c6814d139a26282a6c1c53f0b3136064b58a76960f204c4ac8b069aff0d5c1da4d7d89fa1d2c1604bbf800e2efc50e4d7b876a2dca6bcc78105b20dc2221c44303ed35ce121827a9ac733645ba8d731ac535de6bc88449ae72da45be846316e235cc5b780ed1aea097c12e8d7719fd35ce5b58b711ae62df26bcc8990f3a10826bbcb6b015613145b983c5032d35d60cc8d4c9ae702ac0cc80ed050635645b68b7b04be1d8456b896b162235bc5b98d71900621126b7c0ab1adb0f140c6492192422e0a6b5c95b159e2b9a6b4c9a51652261a6b3c2530036097c12e8761173e2b543308d6592ce29d42cc4ba197422de26b1cb7f16d2358c5f1cbe316e1358e2318b749ac31f541b94d5f87ae214a6aec9df1ab72c4c54b4d5982b2063a6abc71f054106360ab818c9aab237466588e09aa72b546a8cb3714e9353e0768d4d85062db26a5c41b09760fa266ccb7508ca336269dc3bb076e0ed4181835507e134e629f8d17800e345c52d4d0385b21e0266ccb7d16ea340c36683f9088e006c0cc8b6b1a6a34ec4628be516fe113466c80f901de2de437e86550cfa34e46a48d3f16ed352605886a7045134fe3b08ad515ae259c4b58a75166a266c5888845108e1eec69e80071296253c4ab894d12a225644d08aff164a28740d787ef07d2198c3b984bd110e226269cc25d19fd33662268b6b0d9a0fe42238253003606640768b6d03561c0438189a116f219544a680f10ec2252c50b8ad115aa2b5c00383e912e6259c4b5803f13b229d44cd8b111a7e33645bb80b10d4e089469c81cb16de04b414d4cd980e633644234d4780e635060988182976312e425e8bb116e534ee5be86cd07f2006c5c08d3b04ba11346a0876115a62b5c56c896312d625b45a78b1114aa30546a383e9142e286c4a6895513422d140d7864d0cc6238446e87bd116a23ec4224d4797021b341fc848b11ba237c3c28845096e1fc45c086cd08fa12ec25c848b097a2dbc5b988dd17060eec33181af1342253456f8b8d16f61d2c0b48925076a1f644604d458e3a243a6a1c5990b2e)) (q (ReplayFast.packedGroup 6 0x19444fc8c719b9e33840bf4af18abe21f42c98dd5114127e65518aa512b225745728a1f1bbe130c25e8c7113f127de3218849104a37620e1c931170624f45ba80b11a4a00a4007805d00b6016409080ed1c2a38345b4887300da2dac4aa81c313ee2dec70e874116de132428a8a5312d6266c0bd813316e60f044128a938766190c1ac85d093ef2eb47068b69127a2dd44aa8931170603b46b18de51bd22dbc5b984b705720f041db82711032207c33d85470f01070e70a8e0d16d602c46928029001e016c02c887300da02ec7068b6901da04845bb8de516e638ac1aa83d1001e2a4c1f883f3038609f4115824f13ee0b041d2884c93ef0a1449e8b7516f22ddc6f28345063a25544988b83126e2e04007803f0cae1c3c3b287410cf6383c5bd85290aae1fc46ed87831bde373470084c313ee2bc41064dcd9bde12946e6865115462a944ac895d15ca287c1f484c31bbf37cc5ad8b5f16c625cc4b1896b14e22be454b85910c1e377a6e6c55f0b2229d44b3899903092a4e1e88e0d16d203b449e8b7502422de46f28b731c560da41ac833d068a0c744aa8931170624dc5c0803f0cae194c1f584191c521c3c3b28e0f1b6a10c43f88825103e0a1415c8b7b0f0208ac6e687830f3237bc29489f71bb608347038af1152621f4464896b16c6241a715c3d10766340e40c881f1a060dba714c3ef07a20da419e84310582093c3b5866d04f913de27b8b729c4f29c42c84e25826e320270cc4c5195a33a2692ce1907a23494429485187a22142711c0a9013a003a710c3eb07de10c469d83629ac30ecc5b94d259c32383c70c88731ac234941414af1952625ac5298516952729dc54b8afb0b22157c30781e31bbe26bc5a18ae093ef26e44df897312d62a4c55d8af115ee373c53b89f70abe1642692c931170624f45ba806d033206dc33b8b6b12aa387c5b9881f1a4a1e0419c87989c3f131c70d4d6187a235824aac93d12a9387632086470fa6174270dc20f1886145270cce151c1a02c470b8283036e070433b80bb1bc6003a1dcc3b916e5373e5498abb0c4e15842af8dce9c2f2eb435580ba9c1b04547064e158162015c007802b00520a0a058c109016209fa709c2a3054207346644cb7996e001a708c85711c1383e1e8884c9c171f4c42640b18212091c05883f103860a0a058c10901be3834072800d00160fac7078e11175a382c05880b307a20ce41b64e11801a002c05a846d016d383e08480e70c060fac08480df1c1a0394006800b1c1e2eb470580b101660f441b940b1975a039c06f80e50212002c43981b701621dc433d85470b3a0b94321884906e1383e006800b10e602d405b86ab036e088c1e8867b087e155c16c833c9c1b0f5c0c94e0b8486194c3b889310ea61daa704c80510161de266cc95919b134a65b98137098e323205ecd29054102ee05e8009017521ce43986790505381e0f18e058ca226bc701cb43153d373e6d786251b9e20146d64dd78ac2375a6b5c7791ad6001a6ebc87b1bae2272700c5111a6237ca6ffc70f0ed5335609b84c719a937f636a88a911b9379e39187290ca1379649e893116ea2e0c2328dc49bc701742d04dc5898e37a2439cde51b8a00a4084800f00ba016c08a866b0cea378c1b588530f2a104c49b88729bc7379c6f14df988260b926f3c3d1067937966e280290212003c02e805700b6016401f81150cd619d40368de3067202745bb83d10cf237946f3840f0212215413e8dcd06f237641b7840f09360d8c43987d9126e23aa6ecc77d06de126c1b14dcd845604545b4812116f20f4418e8447021203b432b8b731a76208c1d78deb06b21fc440f882517060d141f8824f0f022dec20c82c10f0637343878b811bde37e44b98a9315762bc457b8dd913ed37ee4ae859112b614bc00349f79bf6183c2d68daf0ca221ec3d48aa705fa25864b089f69bf7373c6ef8d870ca137e64ca81849bef0fa40f18df594322d0c4d74df3921a243c45388a91be321f443d8dac9bdf05f44ca89731526189c31285611bdb157c6d74deb86aa0eba6f4ccad0309379e207843108f137961e8893d0a4a2eec24b827c9bc7168405e4dc580520424007811516d203b433c866b00da02646df840f088e2dc4007803f10aa378c49e893116ea11dc5c184191b89378e33587709bc3131415049f99bb2376c3288a9f154625444ac89ef15ca27e44b98a9315ee377c6d7887b0ac2226c6ea85929bbf187c2b08779114e1f8c3e749f993f22cc41938ddd91361e941804ddb8b5a1b546e785eb15762d745434dd98abe228c6ebc5971bab360459c4dd38c4a37460bf8ce11525373e45486d50d953736434893711dd372e1f48353143637265948a029b8f0f045bf4dc5830a26644cd896712d627ec59a8a53064e0ca444d85150a2e1e9426384bd07fa370e1808dc187d227bc5a18a189b7f088c11480591b7b00a40074dbb888e118c2328b7116d608a46dcc099014a003a6dbc22316d536d63b587531b6720944264db18e821daa6d7c5ad0b5e36b632887791b0f361c5514dab8e8624926d4c803108136864928b829b3712b428b4d6399d21324656c99d195a14526a5c0ed06ed35263d385969a870ba4269838e9a7f2dc4293852509c22eea66ccae50ef13346571877898231d045bd4c0f8abe189a5d8c47107e12e7e27082450579) (ReplayFast.packedGroup 6 0x131c2878a5112ce27ec449806d1a5203b408c893d16ea2dc42318937170212b44988b83098e143c529896b133601b45b48e171afd34a61948b97858a0dda449c3b513ee24f45ba80ab16e2118c0588b6d126e2e0425689311706194c03683d7078221245b48e1716e6131c2888a5312d6266c6948b79172e016402d805d0c86191c2e3874116de04cc0bd80ed0c0e19dc2a0854d01761e0411188930f6d34a603685d501f205ec0998b6f0e823874322805d0ba2003c3ed8951805a00a41ba43b593ee24f45ba80ab16e2118c0588b6d126e2e042568931170601b46e78b79076a2dcc263850f14a625ac4cd89511a520f5c5b48e1701f235fe6d8817b02662dba4a8c125029e25445b44d2993ee24f449880ab1b9e0ed45b98b7916e202c45b6806d1a5221340068653103a18dc2c38bad0ed534a649e8b7508c624c45c184c7126e2e04256850f14a625ac4cd8a5112ce27ec526897316b6195c69487f1198e1e0c6f9870f0c8203740748371058a0ca2694c6470c861d0406e819316de2da4099895181f205ea1dac00d00160f04412816106ae0ed41d9843906321dec3bf87b5170e190c3a080dd0a060fb4172836c815702c45b689f7126e2e0449e8b75095a24c45c1806d07a202ac5bd8d2916d225445b58db91b9e35fc5bc80f91baf325c0c2495799c206124a8c0b116da27dc49e8b7501562dec6948b6907a224c45c1806d1bae2de46e78b97007e016c02b805d12ae254425b84c716e620941db495192aa24dc5c0893d16ea12b42888a5112ce26f4107820d033625424abc6071c1e1534663495192aa24f45ba8937170212b42888a5312d6266c5278963169e07ec4988b830cae03b44ab80071cb22dbc7288741135e190432389510bee331c6f28a9f05b21e64341865110aa22a435b88dc9cb3049c0bd495781da255449e8b75126e2e042568511149e258c4e781fb0cae253c4ab895112b226bc5518e5103a2194472bc6d91ca708c41354e5187a224c45c18937170224f45ba865716de1d0432086470bee331c6f282d90f321a0c19e886f03c6106423c4b979b7a2e5a6f3c84d1bcb1fc466387831c0135fe25b84c9098e2dbc5b9815f104a35fa6d9cdb316e5375e0588b6d13ee02ac5bd806d1a522da407c8de516e620947074d2987a2319c4aec105129b053c0c940ab92ba27dc0558b6b12aa02c45b68937170234a45bc86ed063a24f45ba84ad12622e0c32b806d1ca22ddc6c38b731ca61e0c16c879910aa375c5ed86ed095a1f8c3bc8ae512b228745518de71cae12f426183e9033a083c4dd89bf12c625ac4e78a7704de17944a64e578a2238045278a5112c6259c5a78b3511ba23cc44e4d879022131c2888a5112ce29d47248e550fd61f8c6c38e009cab14445278963169e237c47088571c021ca46814e539936383a21ec43d0f6d224e21b88929ca3257430483d10ca62eb404e8ae78b4216243d6884c92bb27dc0558b6b12aa34a41e8831d01622db449b8b81127a2dd425689311706195c036802f12ba02bc2a38b691c4a2dcc64d884c92bb14a45bc84ad16ee155c3c1894d14ea259c4adca510a2d25363768e490b22158c2af8daf1a0639443f1877915be2b94573894d12b225744f28aa312b6379c3288e5311ba216c1678e550bd6376c545823312ce001c4b2819b004d395607d80f3000d394e5a68b4f16aa25cc4b1896b157626ec54686cb041e094c2f54e518bd2237c727ca8d16262d52681c8a7115236b253cc96d14f1318e1f48c63048102ae1e8884d1b7201b44fb893d16ea24c45c180b116da24dc5c084ad01562da46948b7901f239345b9835707a2340a726c4c7026e325c0be4d2981622db44fb8937170224f45ba84ad12622e0c0368e4d16d636e4055810d16d2383c6bc8d289c9b0f44726884c86b30d641d94e4d93ee25540fd860907a202c45b68937170224f45ba84ad12622e0c72686070c0600bc2a087d30ba62e2c006819301693936304806d021a04645b48cd516e6326c40c854d0ba617f24fbcbe513ed361e3bc8d871bcd392e263890c9593194439a8ac9153d39262b085969c8f1fac71bc52d0be5372632883531b922a826afc4651bd127de4fb8e371abe02ea722c65115462c240e68957000d390e118822d17e939062968e3f8b3217cc5ea8a729bdb18946f686269c7b04643034c0198022c8a71dc52708e213a42924e398b6216b42af8bc09c6f1aac3b848e991d22e0271ac02d06ed37be3f88c6f0f0637ba719c4ad1c63118c28b4e2f8abe165a716c60716f138a63d685a09c2b0edc5b9494b9296001a704c52d0b31377e689838c9bb3002c00680b89b9f04342e486029b9b002c00680b68163385470680b117ca385c3b84d8b80da12dc6f44d2596e613c46c54c7193322bc64b389bd041d27e62928b7493ef2eb43b848738a22070e623817c816324c45c18937170224f45ba80b11a4a00a4007805d007e04845bc80ed1c2a38345b488730cae01b40e186ab036e026c6dc827d1b7619ec5bb8b71045614a42ab877b0efa1e0c3cb85d113ee2dec57889f918e2379c6ed865098e31e0c7068b6904fa08ac4988b830cae2a8c4ac8ae51c1231c2670c96f133d31c64988b83126e2e044268dff07822dcc09b8c7093f324c45c18b7b15e224f45ba893717021fc4424883906de37fc1bc83451bb6))) (q (q (ReplayFast.packedGroup 6 0x301c5c086cd0cae01b449e89310ec625545ba8b83095a0dc40c980ed0052041405c805900ba38745bd8d8716e630642888a4f14a2258c4b389cf137a29d4135820d045638bc70782ba86e32dac5b684ad16f201b402b8893017200b44278b6f099233ac2888a4d149e29444b9896312ce28c45a789bd166a02c4106820f1142073c0ce887b1096340c3f183710ef20d145728959143a0fa41178492909f05646f38b7a909713246758511149e258c5a780b11a06237a410c22316d2070c61181050326206607083728e83102c17242bb85762dba1e0c2bd16dd088e05586670782088c498876e84470f0403680ab0de22de405186f516da03e40c2899b12d6294c0bb81c30ca6301c5c086730cce2e0c3a08b7b10322dbc0c38b75127a088c5f280ba903301b40c2899b12d6294c4cb8963139e1b343038b75095a366c60a826b1c9a12dc1158b730c0e2dd415f815d1b751d0605586670e82181c5ba4741838602ac37a8b6d0ca6301c5c08c15098e36ca303c93d0edd0f0605581c30ec6214a0e1c0a316ee02ac37a8b6d0de22de43298c071702199c32b806d07aa0f5c1e08b7516d22dcc25680f9030a266c4b58a530c0e1dbc0e18b7b0e8239345c14741826e1c3c07c86071bde212a303c9311bae131c5c141c38e821cfc5b78b83030f132460a40a3815619bc3338de301561bc45bc86f516da028c5b480f90ca6301c5c0866f0cce19c4366865700da061c5bd8819127a24c43b1860716ea2e0c256884f038621343f88cc7104a1e0c3cc8b73058a00b416c84c7001e2dc46cd8e01017e293c5288a5312c6259c4b589cf13f6266c137826b063e05ec11586c305d60ba40998b6f057e0aec21d850108fa20820e1c06d024a070c6cd484f81462da405586f516da1b3433886670cde194c6038b810de22de407c818716f6206449e8b75095a24c45c186070ec6195c03683d1078221246698d9b16e22dcc092812f025204cc5278a51098e19145b7896312ce273c5a789fb04de09ac058822b05760afc21d81f70a02029c23e8495001e03741ba82c5063e0ba41c18e010d8620866318241034a32da40cc85310960f545ba84ad07822dcc4108cc7170616843cc84c70c7618b41b2836b005a30540078a4f01d60ede4b1822b139e09aa0c3c0ab0de22de437a8b6d01462da407c8653180e2e0433786670c12061c40c8b7507aa0eda111c6530ede1d4c29284e1056e139c1f884710445206603684ad030a266c4b58a530a2e118c2328556830f028c5b480ab0de22de437a8b6d01f2194c6038b810cde199c036893d12622dd45c184ad1c9a2dcc1e081868c0f24f45ba895508c6155e64c8b6a830f18243298ae6814702ac04b80a3015a003c5b5860716f6155c49e8955030d155e1eb8105076a181c32986670cde155c3a9876e830f061c5ba4607820a0f5c4a641878dea2db43298c07170212b41eb86f116f219bc33386570c12155c0c38b828aaf24c41dbc84f1c5216242d0418787ae04141da8b6f0d9a061c39784c91c021dcc3f58e54876b052c0c94187820a0f5c4088b73029a064a055c1870c0e0f5c05581928767074410640b18fd63842055c60707ae061c1da8b7b13ee24f45ba80ab16e2118c0588b6d126e2e0425689311706195c0368029023204145bc800f0dda016402d809716ee361c5b983b316ee2de437680ed095a2e0c32b86530a5219a442685570b3236d43b587f10f0629cc38789631c02273c25b826b04560ae21d9c657127a2dd449b8b8112622e0c5b684ad0dda361c5b9803f01da0ecc3f88c9b0f060edc1d784b71c021c3c3978b6f09e22a721dbcc9b0ca60d541b483a5049a1e6415c866b1b690ece5b683b7076612dc24a8511049a293c528896312ce273c53a8b3504de09ac2cc88a3033238bc721885516de19ec3b282ba86b320641ac4607830e0ed44fb893d16ea02ac5b8846301622db449b8b81095a01b45b48dcf0a2e2de4529896b1336181c4ecc0ed0309181e5b48b7b00da181c301802f0a82373405b85d300b638943e987db16e60f041d9418793ee24f45ba80ab16e2118c0588b6d126e2e04256806d024a27640c38c8116d1061e02b81871c7a180c01780e3001d27661da89f7127a2dd40558b7108c602c45b68937170212b4498806d16f2373c4ec8b6899f333e45b749d996f6385c5bb86ed024a12b45c186570ca601b46f38b6f0ea61cbc264876b0a221aac5268a5116d625cc4b38ceb13b226f415082a3041e094c7074e178ca62eb4051876b02a21d4a707c1cd14a2259c53a8a4f12c6273c137826b1c86302a6f3c06d02a2055c0518b731b0e2dda6e7c0f918ff31fc0c24d7f94ae16644b78a7a912700a406b818702450ed603680b116da27dc49e8b7512622e0c49b8b81095a02ac5b88463112604941da8057001e00bc014860716f238d4669c3d707822da45b980f902f6131c66948939afe2dcc412889310992a4e02d805d152535fe44983b513ee24f45ba80ab16e2118c0588b6d126e2e0425689311706131c2878a5312d6266c6bf8b791b9e064c5b480f900da05ec0998b6f0e82387402e8de59c6a003a6e7cd7f13ee24f45ba80ab16e2118c0588b6d126e2e0425689311706131c44983b50cae00a4007805d1c3a1c3c6f34d7f93ee24f45ba80ab16e2118c0588b6d126e2e0425689311706) (ReplayFast.packedGroup 6 0x13f45b944f789ee2dba27acb8309ea2dba278cb6f09e22dca277cb7516de13bc5c144ed96ea13b45c144eb96ea2dbc2758b7289cf2dd42738b6e89c32dd42708b6e8c7f18fc5bd46478c8e2dea324c64916f530365be8b8316d22dcc6068b7a8aa315445bc454396f2150c5bb4b9996f22dec5cc8b768a9b15345bc454196f215045bb454f8a9e2de22a4c54916ed15165bc854516ed151e2a38b768a97152c5bb45558baa162c2aa493f918a1d54478883b127d251e41d875511e214244a34bed96d22fb45b94bf396d22fcc5b9434386862dc2114c22916d508961128b6a844f089c5b5451f8a3e2dd22d2c5a516ed168e2d18b768b5316a45bb45a78b4e2dda2d0c5a116ed23be4778b8091d723ac5c045278a4e2dd2291c52316e914862908b74817307ec2c5831d017116762ce8b76813b2ddc04e8b70815f2ddc5b480af16e10ce619c8b70814f2ddc0538b6a843308645b540ad96ee2da40568b6a986730cc5b4409f96d2027c5b540a996ee02a45b840a596e202945b5418b83162da219bc33716e1155e2ab8b7681432dc40508b68812b2da404a8b7081670c740fd8177016502ee18e81fb02ee162c05d40b582ee07ec2c580b485cb0c7417245f58bea2de22fbc5f716f117362e68b7a8b97172c5bc45d18baa1742604c60918122dca2e9c6090ba5173e30485d50b9d17265bc85c916f502de0bb858b063a02da0fac1fb050a07d20b6c60902ee0a140b6416b86f20a140bb816a82df0de4304817702dd05c61bc828502ee18240b842bf857e2dba161c2c316dd0b061608b6e831f063c5b44195832a2da2322c64516f5156e2ea855a839309440e441c783f6071a2acc58b0ab107ce0f98b6e83d32dbc0f48b6a8237046c5b64115822a2db208ccb7902322da21e7cb71079e2da21ddcb7307762dc21eacb7507aa2dfa1e9cb7507a62da21decb75077a2dca08fc11f16f104460888b68877f2da41df8b728ea7182447882850ea505d61bc8609050a05d20b9c379050a18240bb817287c30de418e8177107614241f0419383262da20c8c19116d1065e0cb8b68823b2de408e8b6c821b04345bc410796f2041c5b4411396f2044c5b447038e062db22fcc5f916f117ee2fd8b788de72df43798b808e032e043808b6c8df72db45c086fb16f9301e5c08c0716f91bfe5bc86ff16d91bf65bc86fd17011bc65bc86f116f91d8e3b18b7c8def2de45be86f717011c1e12885d50eaa1c1a384c755118a094438446f996f22db437c8b7c8e0b23143aa85d50e091c2e46282510eaa1754385474597061d145bd473996f61ce45be473b97061cec5be474997061d245b7474f8eaa0a14304874e98231d543048c8e8ea31d5447882850ea11d1e5b7874716f51d2e5bd8b830e962dba15ac2b516dd1d0e5be8b830e862dba5d1cb7d18222dba39ecb6f0e7a2df23b8c77116f91dae3b58b7c8ed31da45be476f8ede2df24a2cb7317462da2426c84d16fd1c3646282510baa1c324a1c8c50eaa142441d88f112892506462850911e220ec4a0482b918a23c4284875512850f2e5b98b7507962dfa1e1c3c316e90f265ba8b6907922dca1edcb7516fe0f6c5b843df96fe2da41ef8b748e9b20ac418878085071d341604115822a2da2110c1b507da1c04436827d050619ec06c8549124e003c12781e504413a1623287611d072284740cad51cff2cdc59a470397021c0c5bc4e7d8e421d7a15ec2bd044e0b0406f892687872dc41e18b729cf71aac35286549cf3022c0438b770d5f1abc5b54e7781120612492c8b7104e249273ac76f0ee21ce46034e73826a06026e8cdd10c4d380e43e887b0ae219447018a668607079c181846d088939c623981b5045139be42c88571be1399e49b8c070ed926760938e6692db2674193896d13fd39b642c819f1cd139ae1348205139f273c5a889ba9cd3083c67688a29ccf03bc116817b01aa26545ae89809ccb0bb41758d6a8c8317243204e63907e258c58b8d4312df25bc50a4e618992397e09a872f054539762e386409cb715d43204e59833239561108b6a9ca32114726c1811c2f2c54708cadb1339383e135826901ea03bc0ce8d96969f37ac44c4963907e2c344b18b4f1bdf237c47088ab115237ae42c885b144136f606b8dbc9bcf1bc432a4de3975a1dba15ccdb300ca0ae26ddc197022605440ca4db584d6099c257819f144328841f44db385720afc34c81f69b0f1b843ae4d8587e2125428f4ceb8266334e3908c8699330d5426f83b097cb015c5d8c0e1001d2c8e036834095cf021c6434ae58a82150c32a87810d2e1eda551c4630a292a762318de894eb34b40c249f788d62ec24b9c4b7098a25ae15c8b6e92cf0dcc24d827892bb06144acc99b12d6294c71848538052048a428c15d049213c415f482185aa105a292c4b7098a0dc66f58b728447149c5dd84e30a49070e10780ab92de270a051c0a306e2070c42940a390422dac1118b690386028c5bb80ab0dea2db43788b790ca6301c5c086670cae319c08283b512ba2144498885290a32e0c3a98c6712ba2dec08286cd00da259c428893d12aa2dd40c984ad029a25624b3cc6700da1dbc49e895516ea361425689599b0e2dca4a6c22f045a365a449c1d11c89213e59f8b2290972a8c328437190422dac1118b690386028c5bb80ab0dea2db43788b790ca6)) (q (ReplayFast.packedGroup 6 0x305c5bb44e996ea13a45c148c59706231461f8b7c99772e0c66d8b7e993b2e0c5b98cbb16fd323e64e8b6a98bf2dfc5c08ccf16e930de5b58c3716f930665b98c1916d130a65b48c2916dd31563aa85d5118a317a610cb6b18422da25f4cbe916fd20b64168b7a90632dec4188b7290372dfc40d8b82903f2dfc40f8b72977336445bd482796f6209c5c1482996e620a45c1491d97722dfa40bcb7b102e2dfa40acb83102a2dfa45dc8bb1705244648e8b82916f2e0445b8b8284e709cc5b641bf837e2db20e0c1c116d922264448b829117222c5c148bf92222e0a122cb6d048a2dba434c869170121ae4358b80854f0a9c5b742ab85562dba154c2a916dd0ebe1d78b72911b22345c141f183e22dba436c86d17010a1646288f1117d093e142824e837706ec5b541b396d606cc5b641b796d606dc5b641b596da06d45b541bd837a2daa0dcc1b916d507be0f78b6a83cb2dac0f28b6e842308445b541e796d6079c5b7446d96e211b45b5463b8c762dea31bc63716f515ee2bd8b768aef2ddc2bb8b7a8b0316045bd483396f62dcc4198b8291732e0c45c8b8089f72e0c27d8b6e89f32e0c27c8b7288d72dd42358b6a88eb2dac5ba847516e111c65b5847116e911ce5b5847316e1085e10b8b6a8427084c5b5421b84362daa5d7cb77175e2de216cc2d916e10b7616e8b70866b0cd45b8433d867a2dc219fc33f16e10cee19d8b7085ab0b545b842d785ae2dc21a0c34116e10b6e16d8b7088df2dc42378b7488d32dd42348b7097772dc45dd8b74983b2dac60e8b6897c72dfc5f18b688c0318045bc41eb83d62daa2bec57d16ed07b60f68b6a8aff15fc5bb45858b0a2dea04bcb77012e2da204dcb7701362daa04ccb6b01322dc2049cb6b01262da2123c24716d909261248b6e84872db41218b6e8c5f18bc5bd42af855e2dba31cc63916f518f631e8b7a829b2dcc0a68b6882a72dcc0a98b6882ab2dec0aa8b68829f2dec0a78b6882cf2dec0b38b7282c32dcc0b08b7a82972da40a58b6e82bb2dcc0ae8b6e82c72dcc0b18b6e82cb2dec0b28b6e82bf2dbc0af8b7a82af2dbc5b9815716d11bd65be86f516d91ab65bb86ad16d51aae5b586ab16f91cfe5be8b830e7e2dea2bacb7b0aea2dda2e3cb7b0b8e2de2316c62d16f518ae3158b7a8c6318c45bd46338c662dea31ac63516f52e4e5bd8b9316ed15e65bb857916f5160e2c18b7a82b72dec5b9815b16d120765bd881d16fd2fbe62a8b82904b2dec5bf882516e505a65bd8b7302d22dba0accb7b16d205645b7482397062dcc4118b7e87370e6c5b9418983122da21e2cb7316e20f145b443d796d20f5c5bf43cd96ea0f345b84bdd9b8e2dca1e3cb7316fe0f1c5b843dd96fe2dc41ee8b68909321245bf43d996ea2da41ec8b7087a32dfc1e88b708a3b14745ba46038c062de22fec5fd16f117fe2ff8b78971f2ddc5c78b78975b2de45be8bdd16ed1db63b68b7c843b08745b546af96ee1abc5be4215842a2daa353cb6b0d4e2dda352cb7d0d4a2daa351cb7d0d462dda4a4cb77175a2df22cfc59f16ed166e2cd8b768d532df43548b768d6707ec3aa86b28d631d542c586b082432db40908b78822f2db45bc811716d104260848b6c820b04145b4427784ee2db213ac27516d909c61388b6c821f2db40878b6882072db40818b6882172de40858b6c922b24545c147658eca2df248bc9171705238e4718b8091cb23945c047678ece2df2489c9131705246648c8b82925b2e0c5be892d170124be5ba8b83125e2e02495cb7f170624ac5c0493996fe2e0449c8b7492672dfc5c1893316e924c65bf8b8312622df249bcb7f16fa24dc5c0493b96ea2e0449d8b7c927b2dd45be893d16fd24d65ba8b7d126a2e0a447c8f1111d21c646288708d6b162c0fd86b49077231441d85090eaa2522091c2510baa05dc091489196e62fbc5b448358c1220ec47888348b0f162c2c345898c12162241bc8f111210de61bc883b11e220da417cb83105e2dca321c64316f50ec61d88b7297bf2ddc5ef8b78970f17545c38b7a9183231446048bd918a23c445e4b8b8c122e2a41cc3790c1223c441c48c391e2230a494c929170530165c18b7316f630145be424d84a20932125c28504a2092a13ec27d16d909e613c8b6c84f709ec5b6427f84fe2db21d3c3a716e50e961d28b7287270e4c5b94395872a2dca1abc35716e50d861b08b7286c70de41b148ed91da2e02473c8e717010eb61d68b7287570eac5b9439f873e2dca1d0c3a116e50e761ce8b72865b0cb45b8432f865e2dc2199c33316e10c165b9830516e10c6618e831886570cac5b8439987322dca189c31316e50c361868b70872f0e5c5b9431b86f20c6a188c31116e50c2e1858b7086130c245b8430f861e2dca18bc379063a0c5a198c33116e1141e1bc828511e2141a18ac379063a0c520fcc28503f107de0fd81f697f72e0c5fd8b7290eb231443a447983f6142423c447b863a07ec23d4477863a142423b435586aa2dca158c2b116dd13ce5c184f316e5140e28488f1050a140a1d1c3a316e5138e5ba84e317050ea61d48b7289bf2dcc26f8b7489cb2dd42728b728a0b0de414288f10a12141215bc2b716dd246e48d8b8285670acc5b742ad855a2dba28dc51b16e9146628c8b748a030de428488f10a0113fe1bc8509050a13fa27ecb8316de) (ReplayFast.packedGroup 6 0x126c13f4f1586820cf40168be49e27072c7544be587622f9470a4f118f560d04787c05908893c3609a86249e171fa44214f0981162a72783c4fd07713c163d783189e07021c780c1851dff385c4224efd959e27a25f9c80117e53bee3f5878b11c13be6412884c9def227447a88dc9deb1c4c3ad4ef38af2190a778c36306dd3bbe2d185a70cd2156a776c5f70b453bae5f786469dd322a446f4ee78e96191a772c74b0c893b8e0468329108a27ec59b8b0e9dc3171c2c2c5850f0134c639084c9121a34c45514edd83d20f02756c24304f138760f482bc9b8b22944764be399162a8a4dec5d51d5a2dd216ec2dd00da387216ec9bd19e224dc426892b1dba0b741a184731b8a02245f14edf9bea083276ec7f10baa2dd438e84c7026e1d7c6438add14b201b450a8e9505ce0e3a76dc5430f313a4e08e800e9b8b38744de8cf112560b546e283429c3b0b5470e8e9d06de016c01480db001d387616a89bd19e224ac7498ad9104237166a584471b8a387276cc06d1abe155a4cfc13714b2267c0c04ed795ba1d8276ac4b712413b4e25b84c50e963662768cd4d01b209f2767c24304f93b360cc820e84431ab41104ecb90aa227a2aac02f0aa93b265be87689d8f1bec762cb7d0ee13b0e09b81809d83320c0c04eb585aa3ad275cc05b06353a2638086549bf3266c5898ad70ebd2f8e1f682d51d3a0dbc74480db0faa0d8c70e4bbf830a0fa4098812b00fe2efa4dec9bd17c52b662078413067926f675c80a118ce37e449589bd096e131c2648891075e036c28449bd9d72307449b84650a2a295456d8ad90ebe3ae460e806d126e119428a8a51166e26f410681cb125621341f583ed0e1e1c74390882502b214041604eb99d2a37e65f183eb126e24ac75c806d012a3074197833308ca21343d7831b104a2dd438e886b1bf13afe3468b869d733ae44264ebd8e1e1c743234eb99d720fac3d7831b00c2065275dc6cd0eb53ae642683ad03293ade081810f001d3ad6683836e9c9720447254eb3881e104c19d4eb185aa0dba757c4c50a253ab638e84c7195d3aae2398ea9836a2ff2657ccaf0ebd3a9e4b7838e9d4b31bc5e64ea38cda3532750c6cd1a993a7e12182be9d3b0b541bb4e9b88ca3a663b08e97989a145a5bdc46516f53a5619f840b06813a4e206841106793a4608888909d1f0c1c19e4e8d926e33c2745c8790f6d3a2616a8e7b06ee036c1b74e8785aa0d0a73dccc7068539e60888105112239c40074e758af2191a738c09703292b8e3bc8b0116522b8a733c87b121d39764958c9c96db17cc2958b6c97e32efc5f84e5b8fc220f43e285ee9c7b1f3c5868b5115f12a365898a8c966b2cd459b8b60943b28745f84e2b849a0ae270ec3ed081e102c1b7837701b638746838e29067e00a46638e2b11da38ec3cc866f0aaa17ea71dcb75109938ae1f688c29c530c1c1828781001e00d43cc4e238222319c710c00f060a0cfa70ec92b11ce22dc1b18cda9c1b21ec4834e0b9186239a6ffc0bf001d37d625e8df49bf31d7c56e8a591386083c0cc84169beb130c2648df694332d0c50c83e8993707846fa83e8976f29545c0cc4b0ebd2dee659851096ef1c743af4b738ec22edc1374b6f85ba0d0a5b6c5f30bde14b46d74b6b9256336a478c0e504f11d562ea8cee8cf3105433c81c68e9b27e429384df177518265bd874d16e50a0e47886090eaa0a0c5b7422196ee2db45b5822117010af65bb8b6b057a2dba5becb6b1cf62df25c1ce7916f924965bd8b81124a2e0a5b8cb7b170239d45be430396d62dc45b9830316dd2dfe5b68b6b1ce22dc25bccb7f16fa399c5c0464196f219045bd431d863a37e23a0c31d0e81028e5bf80a316f925565bf895516f92dd65bf8c9b16e5181e5bf8b750c0e2df2663cb771c462dc25cfcdff16f92da65b68b75173e2dba572cb6d16d238345bf485396f6396c5bb45d596f6331c5bf425196f22b945bb417784a205dc2ea88529b7f2dec2ea8e1c98df2e0c6378b7e9b6736fc5b5496792ce2db20fdc1fb1b662dba15cc1fb05722dba692cd2516dd20864108b709b27364c5b74c9996e632645ba4de796fe2dcc7158b7096472c8c5b8422396ea2e0c1118b7097cf2f9c5bf4de396f238f45b44a9396e62dec2ea8a929bb338845b84dab96de2df46d58b829b0b36145ba435996fe0d645b9485196e621445b743b596de0ed45b44d3f96ea34fc5b7492796ee249c5b54b1196ea2c445b74dbb96de2de46dd8b6893ef2dac4fb8b749b732dac6dc8b709b9b2dd45c18e3b16d536c65be8b6f1b622dea6e3cb791cba2dea6d3ce2916ed36465bc8de716f9162e18e858b03f637626bec31d0b1605dc6e64d799c162dfa6b9cb7d1bc62dda6b7cb7316fe35e45b84d3b96e634ec5b84d6d9b4e2dfa6b3cb7b17062dcc6be8b6e9a6b34d45bc4c6796d2319c5b84c2396d2308c5b54d219a422daa53ecb6f1ae62db2284cb6916e229f45b7421f8eaa142410f492397062dac4918b6e9a572dec6958b78999b2dfc5b98ccd16f533e65b58cf916d1110e0fd844297a72dec5b88b6917a62dca6accb6b16e62dc45b48d6f16dd336e5bf8b731706359c5b84ccf96e22dcc5b48d6d16dd06365b48b73031a2dba651cb7b16d235645b749ad96f226b45c0415196d205445b74c1398262df261fcb7f1706328c5bd4c1796f2)))) (q (q (q (ReplayFast.packedGroup 6 0x3f9461181951fbe065a7f3c111001d3f96082814f03252a965528650952f216c4704a898e7e191a53bc06d013e308c056875d020a2b5c0c98b13024a22440a78a9714ee204454486251fc7176c2cc4fe1820a3f7e0888155001d3f762f785b10b5e35aa7edc8a512193f660ca8193020a319a7ebc1cf04193f5616a836c9fa7149c4fb84e113f13f462d185a70cd23f3e35386549f9b285c28f4fcb87aa13ac28f89f71f930d541b94fc7836609e27d7c5271f5e27da7e2c8590a793f0e1ea852713f227dc26f849502663f0679b81809f7f11d41a04fbd97463eee0b286469f730db413c8fb784860d8a77ec245177526a677e89a89647021c5914fb58bde17cc2d785b10a5a14bc6b54fb38f1e0ca27d8c3551af53ebe26f89f89f5b2ed44cb4fab8e5a0a8a7d4c0390ab13e9e17683269f4b015c0ba4fa38ee21dbc37a8fa18e7a19527cfc7710ede1bd47cec7390ca93e6e33080230361287e50f83e89f3316842d4805d0b113e5e4af8a849f2b32143b04f93826e1c74696817e9f2306d46db4f8f8aea16827c6c68d123e366424c88c0984b19ac6124f8b8266321a544cad315ae2d445898a8914ee165c2b0855f16d93dfe227832699572cfc6554bff80da2ffa4a5cb3f12953de62a085a0998317143288cc114fd3dce4ab8adc9ee304cc0c04f659b6e072478ec227005636da630c15f0c892a760e48224942f138450b4a3b87d2318451d4a578e1e18fa50bc4e707e128562d085a7005e156a505c72109ae04cc15049bd84fe09f4018867893371b347b28f1d137a285c5058a9d098e3dcc1bb82c513360d147b88f7f00da3de40998e7d15ba296450a8a57070e14541738f89888e0d027bfc9bd0d9a3d9478e8a1714162a742638f73133633ac7bcc27f1a9a090c5cd8f5111d93dce1bb82c505b23dc6045846315463c661948f0994a227ee59b89fa9417285c78e899b068a3d9436686e31ef6282c54ec92b1d4a0ddc47782d905c60c72505c137098e20441c68f731416098c5ae89950301285e4de8f1d13363d9436680ed06d2036c7a888eb11da24ac2638f6d1e120b7478c86e3023e213400787d51ee22a741b18793067e11f424a849b0bfa01840328a170c6204cc1614f19898e0da40768f4b153a0cfc0328f1906120fc278cc4c708fa125424d8a17024a04cc4b54a9d80da357c04c49bd9e3a266c7b286cd137a03b406d8f5111d623b449584c71eda3de442686e31ee23dfc3c985a300da2a7466349bd9e3a266c36689bd0dc6180c71685430fb603a42a08f5106c60fb443b88ec937b3c744cd86cd137a23ac78c8f50937b3d9478e892b098e0ddc4cd83450d9a21343f887d5137a01b467a81371f1217524dec84d0faa24ac1bb8f8b0b461e5c3c089bd0f5e111c23183409f171f543d687811f131e54476849d11853e0e2d385a90f5a1e5c3c04f7f81da3d2c7b685789e3b3d9c37086cd1e3a3dee716884d1f0e175278ecf7b1ece1b94370899b0d9a3dfc3be87db0bfe0ddc01d8f1c9eff3d9c370899b0d9a3e0c7bf85ff1f0f1e5c1bb4f839ef63d9c37286e113361b347c18f6b0ba617fa7c2c08b1c493e0e1bb8f6b00760d8c2ac849b0cee09ea7c0c6030fb63dfe07485d29efb1e5c2ac4f7b9ece1b847b286cd1c5a33c44268543105631ba7bcccf11256131c1a2884d0fe21f542ea85431c5a17f408f80db0c6a18b4318800f06c6168c24a849b013a01641618aa30266377a508cb1314213dde3128f758b56180a76dc2d91db53dce263871d176e144a698c2c506d9266e7b286cd06de0dcc01980ed1ece3dcc18e88ef11da24ac7b684c71eea118c28a8a531626266c5268b5d16b6229442687f10baa243469882e10e1e0fc40c08499093e049415f4f7580660fbc1f582e50efa230a7b9c37306de3d9c16c8ea501da3db47b94ea592563a927b9c2d9175717544264a3980da02242368340942f3d9c076818113362c4c5298ad70a2614541fa844d07d2285c50f8b3f159e28e455284b517561c643af4f718baa3db609b871d1ed337e40c04f659eda3d947b4836f0d9a24e4477837300660c747b7cbbb1272149a7b6cf671eca0dca7b5c0e90c053da67b286cd06e63d9c49c88eb093227e27b3c6e10dca04827b2c84d0d9a1f5462f86e10dca048430180e91e2e0d8a7b1c3051ec63d866838f609ec70dbc1d782d51eb93d861828355074a2eec19e82d505b20fc478887808baf175c2c84f5d89be3d727afc5d10c853d7627283f09eb7331c19f4f5989da38527abcb9b04f53d5606f827e9ea7042440c4f518fb212741b14f4f9a0e0dca7a6cf4d05ae3d0c0074f4d86ee3d2e084811b001d3d261828f449e8f0d541b48bbb06753d165dd83409e8704247954f2782363c9a7a0c87d14413cfe126896a9e7b0ec41d78b7505b20db419f8dbd80ae36f279dc0d7075d3ce648e87d9076129265258a489e6f03b41b94f35977613942904f3388f20d02798c22717fa19b40e44f2f860a2dd43c0843d00ae018c1a08dd9886e1eda21ecd611bb210f41b4833c9e5b0434795c35706e53ca608f8f2785ae0dda792cbbb06790c763ca831c9c0b38140f0443d86ee0dcc16a82d705b20d54683835707e2003c3c08cdf06822f9402e843c9e472e445ba4f21838e353278fc3090616003c1af87809e3b156478dc6771a993c66072827e9e2f) (ReplayFast.packedGroup 6 0x1ab42d24aef9c2a35ec1898aef06ed2ca630086030a821c22427c887109e296a593c64700ba160c0338225163706f432a4b1382ce3854034864696133a7469d4b039af62bf61aa8afb9776147a57cc5c915ef180c32286430d2a41ca57ac467108e2c5c58a8ae9815633845744af386ee27dc3a081b312cd2bbe1aa8f2d1a0e1e0417182e1001e0fc40b3830f1c290c461898311001e0b7c1f84aed88ce0ca44ff8aeb93823844574cc4b041a060c14a875e887b0eec21e4ae187a23cba549c05715252b7e1de8f6095b7119470f4acf820a388a525c3c31e6928fe5258a3e9327292c4c9498b9496262a4bfca4b12fd26ae52589aa93d7292c4f54a09949628224dbca4b136d2a965678aa4959b2b3c5664ac7959e2b1a541cacf150529b65678a6c94c32b3c5304991959e26424c4cacf131126d656789b4958b2c245814a8196122a02535cb0914d5279e58489e6940b2c2450249f3961227ca561cb2919a128ae5948a2a87d32ca41f449539652254a560cb29164d29a65948a6893e32ca44f84aaf96862aba514cb431451001e5a18006957f2d0c5a04abd96862c6a556cb43158929765a18a5c938b2d0c4e249a39686268a532cb3f1559296659f8a6493db2cfc4f6449394b2124a204ca590811275e52c89d68d972b6c365468b95b61a2a518cadb1461015656d8054951f2b6c5474a9995b62a624eacadb13a92ae65898ab881ab2c4c06a4971962625c2013cb13004d2ad659b8ab495632cdc5584a35966e28d24c1cb37130525a659b8968929f2cdc4a747cf96a21f3a3c8cb510f212aa65a88aa88ccb2d443324a2796a2289a4bccb5112f12ade5ae8ab6953f2d7454f4a3396ba28ca511cb5d144526065ae898092eb2d744ba496596ba25923e7caf90f9d2aee57e87ce95732bec3e74ab795ee1f3a3d4caf50f512ad657987a88f232bac3c84ab395de1e42558caed0f211de65748778955f2b843bc4aad95be1de2365cac10d952aa655e86ca954f2afc3654aa195861b2a54fcabb0d951a2e55b868a946f2ae43454a35956a1a2a519cab30d151996554866494632abc3324a2f955a1992516cab10cc91946553865094572a843284a29953e1942249ca370925289e5198492944b28d42494a239462124a217ca2f085d286e516842e930728ac2174981945210ba204ca27081125e6511840892ef289420443e994360fa206ac98301a925d64c080d480ab25e402a497192ee01524b4c97500a925964b88054804f25a4013494f92ca009a003c94f000d3dbe1e883ed05ba3dba81cc31b067505ce67c810518463fa20b8c173001a05c221eccdf08793cbe0068f2e952700345494f3d8fd640e270dc4651c353c461e38f3c9c3f022470f4ddb8e46376a6cfc0731b3d0c2e1858f109c470f147114bed97da055a7cbc0cd1f2d3fae7f58fe89f730f4c7dc4f8d8d223e3251cc08b14713b4e2638ed298531c846144eb587763ad279ac3ef1e6942665ee8f429d1f0f147474c19898e30626f0c1331bc130862328c2097d7132c5f54c0387fa300a84bc4631145417649d905ca12b24bc6e65093925e088a3a6c3c30e9914261e785089fb30f3c7ec5091877a3eba847c3bd0a4d42364958cf089ef0f34111430389ee0c0a845c3cd1a7d359e0b48d6699330ef464c508997ba33c21accbdd06b1421e1e38cf0a10b0f5462f4945877e2512221c69f0885420e2758d7aa10333e40838c2283af075c106507788d6139c83b507f848a3b763a48edca0fb249c5ef507b82c6003a749c6a70b41042e0858e92a0f306dc32a507783ce111283ac49f04fd41ce37f8654a0e337ac451506f89d605a470a506d9a9a09fc0d9906b8486003a834c1b51a99419e0af800ea0cb199c3844d759aea083a831c5c90c85418642d889ca0bf19540e08d4ca0bb2df45b8505b85d20c9a82ccec51b221a9439c876ea0af150432a505592923e7a722c3b31c8a0832829c05702d6002c059505183a21c6c151504f83b60a8a826c597114208342ae887903961a82825c43104fe353424b840d07e14126036817ca08f11d429350458d1e168a821cdf1114141062d28e55036e156a81fc26f054607f4816503d9292169281dc9490ee1273613582a119ca273281cc52d0162393c2f94b5b96ba2d6a81bc19b04dd40d62b18596a0671c7c3af50318ede1bd4817c73b0ca940b6106820f039e07340ce819b1b2d2e562f78b950be540ae29585989387237c47088a9114e39bc4508b3d14b2270c1d9820d039e37ba814c859194d409e43f88a096b72d6c4875025a042044c08388912047308c0ca5021832e064c0a68c22a03f36442ff501d812e30cc2cf800f020e17fa80dc20f0346243280ccf9503093b364df8ecca02f04d480ac71f190d404e09a871f200d26c659489b0a0232ecc73e500f96fa3e7a806cc851cf9402e0b0800ea01302641828340a00f1b84802c75d190a0602801c5c9124d40062a285a29fff21ec4504d8f8ef215c46c78ae09ffb0bb41748d889ff71b843b04ff989da0ec252fcb0914bd3e5e09a812d1f2e17127fbc08703093fd644b890a971b21e45c64ff38d1a1aca7f8c8591a053fbe34687509fdb36f413c4fe9832a3fa40cb4feb812e30cc0a8800f020a064a7dcc115032e064c0ab8151005a00ac1b68fb9093609e2284c5091fb23fa608881509fbf)) (q (ReplayFast.packedGroup 6 0x119c67880bf01c624e430186cd20e61d6c33e8add15a2278c0558c390542331480d502599761c846f191872049467e4db8b4aa30f065c0c98097015e05d48a880e314aa180c6258ebaa2eb08fc2b88a6b1391409686d8de3a2ea466408c8cbb0992378c8ba9025233e1cbc81084651d1a12b42888a4f149a29445da8ce5188239fc8c3918f234a04940a0813b032232944a9806d130e083c07f819f1cae212a8d2c2a1054608c411781cf20e1468e09d91a1845a0a828cfcde3233b056c0c950258df244f481281970326162c86e8e2ca33726dc5974de3a2ea378c8ccc93d19e140fe4e6822f045a293c5268a51176a3394620903ea2db1ce46c890cea1c31db42fc8d049bc7046487091751976378c746916d032e064c61180a301c603848cb8600a2db11940a2872f09ae12b42888a4d19ca346c8b64de38df2065c6f18f810146465e70f836ca32b1b6477451938e4e1cb426b84ad0a2229345288e7f1146228443f88f51cde37ac11783491445438608c90e0a323228c73788a0a1c34384426518f8336020c107518d90b21bac470518b90ce14fc5308b1ea31308b45fb518783a2157c43e8a34a2eb04648ba5185921a45fc4538cd8a307117c8c0c19d041d45fe487890d1be621fc455819f22fe36928bad175032545fe22f820ea2fb194c3a8517b957a299a8baccbb024a45d48bd872122ee1d7a8bdc14d11220dcc1bb8d07007645e62e98600a2ef2b7456b8ad113c6356c8b6cc3922d945d687a91739c6a065a8b8c77d0ef620e4426516f8012002c0ba516d9022135c3138625121a0a842b085630b56034436387c90c02180c2e191250cde29fc0088ac30f0615628b5c0391c5945a66118196a2cf2fbc3a58e74a287450c4504b8d864e2e34450514d93562cba65dd14d1bc6046465d819322ce054265dd14d023233c449886030b5632ec8a3516780760dda8b2c7430ed932ee38f875f15ae356c4268823028a32ea8b1c57322c329b4596514da29a04648a383b51b76064c8ae8150a2bf0b5c1b6515d805e00b4300915ba21e0db28acc6010ba6455e0748372a29b451c08c86cd227621344118c6f229a1c7c3ad8add18f645445c85155897613048a9cd27165e221a8a8c4c5154545061749140a29f0564772514d926233c28a5cc7b0a2d45260568196a28f2fbc42651458f86237a8a1c08d041a0c9c214914185da221a89fc823109944f60cb8193029a319a89dc93319e144e672a8471039144de6c8873b226b1a943b75133845e40b2898c935044544be49a8ec4a25b022c780512b8ca619a43a9876aa2532a0c503512789be0dc2706cbc3224a2f2c4548e0ca24b257c54285c2a2473b143b687710e7619a435a51218a82252432a873b0ed1447e0448598a23b385456f83aea237018402f84449e1f016c78751198b4e445e007857d0ca9445604485a6a1bb015c86e5113875e35ec3d78834a22301b42cc8096a21f1f6c2e9510d81123c02876c7fd0fee2f2a575c08715d604cc876871b190d442e45c88eaa2131b7c36986509e83228c44c84531e81441e2a185fca20b059c04d85791e6943c6878875e820f044c083800ea207059c1828e14a20320b44138780a1ff0a84151822d045e073c6cb50fd94ba299a87dc06d032d43e61c7832721ef27ec50750f582aa053c00750f38eba43c66168844a1df2f0c4af8bcb1162194257ad09d15db25243b44aeb95ea119c576878915d62c544ff8845064e1eec3d0881390262b0c58250ed8266021c57a846715da321c0c190d50f7632243c4871513321ff46208bcb041e197455250eb8e421d72576c08715d943a632f853ea177180c2e490bd213a331c85d90a0968318fc32385c9198e2d02873c65521cb1bf47e750e38e36212a123cd4d04fe06d412383f0a14b1dc4852876ea1c3064c0cb863521bf05540a7860121bb00bc00750db8326065c0aa814f21b330cc00750d78326065c0a78c669b07119c7368d82a1ab04cc869c84521a3385c0c150cf8e7218c432a86690bf9433611887271152099c865c9d7154142c639c8631216143266f58b4f154a2cf450f845f095e06742044aab8dd6067c42c8aab04cd2ac63f28857107e2ac458750c78c5a3bb2862c0f5033605ec7d6826ea17b180c85e90c38c062e842e4894917bd43060cf88590cca26ec1034d8d86860d043cb8d8ca17f003c3c086930f5e01aa85ec6310c5a1f4c7168d350a8615042cf80590f0219543d586a0a1730b1401b8329088e08a2859d0b3217242ec31f85751b22180c2fe80d7006a003a85dd0b90c5e25245cc85a4a173018c85a50b38e7218cc85950b78a8217f285ac9490b4d28962678a24a07b40f42bc8575216603740078949182d42ce6c890b1a0ae17f281ec6430bee40f2512c22f144942be42b88d8944b129c4558a24a15b21f445050ab954a212c5e582cb194942a61438204a14f180c32290a58e723642851cd910caa153c71650a1a13a191c32285790aea17240078d91213f1514716509d8e72364484dc6551f9f15047164f7d8e12199c2d24f6196ba16a279ac6431e5f17dc5ae85a49c47043408f800e9c3f00ec7be4cd18cd238b25a0c62f0c662d045cc85a296bb1ab47e74b51965218bc59b86550d4e169a5a0c0610af22d045a1c5430b452d062e387810b4e168c3db8541167f1a4432a4b378a82) (ReplayFast.packedGroup 6 0x472c3b09019025e04a456b8ad501ea360473f894b0b2e166452d91c50c9621f429f885711312c9e7e983772422146450b82e1036a0b7c2ea82791a9a090c15882ad20e6003c323868f164d34e679181751606022c4c380ed0242043408f8e23007e484c90b921908ce360c5e6882316ea1c743c1875f15ba2b5c0558ce11b02083c8c7817d0b3219840958d389b07119c045893312721c743af8add15ae2b540558ce11b0239fc8c7817d17c2360c0958d16a433058c2758fd303ca25ac49982c105060934329868d06e2016c89c521782ea2c0c0768ef92427022c4cd9018a423484490981e9054e4856839827ea427057c0b2800f0366484c86e854f17fa481c5b489f6a42718043198b6923d9484690690730caa483e78d8e2ca41b07a43a382c0a4171544007520983ca003a903c7470ca948160f482c0a407058c4b5824523db27dc28f51e792723f4a7b1ce9d142d2c0e0ba8f23130e479c5818f8b13361d8456b8d5b15ba02ac74e8a1701123d8c2238bbb041a3ca41b9837706b6126c0e5800f078225ac426870f024a05943f886250b5647b27b1c9871e46479c7e68b039c4603b40ba808923c63d9c3b08add015633840be8125240604dc2758f631605480e8458175011221348ff85d5088e14645dd82d9041a0dbc24d9201839625aa8ffc84d237e175402d91fd85b20cf28f3cf232276261c23a91e323fa01b47e6847501da048408f8e2323ce3d9c0f28ad317fa089c5da81990cda099c0e486b104560b54346833b00c20aea8fec9871e46478c23a913b02ea47f47e6ce9d1f9947f623a80ed0242043471191e71ece36e40f28ad315ba2ff41138bb519c20664336817d04ce1ac4092822b0d1a0aea8fcd1f90a3d47ee42d88ab114e36228fcc4471776083c122819904f147de2448240a3eb25ac2238c90a3e7209483751f18efa1dec41c51ef8dba1b4432851ed8c02180c3378e1ea3d719b435851e78ec21d7c372870f0e3a042c0b291e6a3d3083c22981e3040d479e23a809903ca47768ee8bfca3c724e469f51df8ec21d7c36e86d10e32194251cccdf1471088e4998222a39b1e2c8744f23930e05d4791808b179247348e591e3024a04dc8ef899b0e961d847758ad70aba47966c085969793118c04580ed0242061480c8999190627ec6a88e7f14a62b5c19485971146145c3af83fd0f1a19fc5e451e39e4605d404591cd239644fc8efc0c108c6022c1bb82c5065227fc4fe8a791c22312c59c85970b3234f43af867f003e477a8f0c08b14a2294c52a89fb1aa239fc6418c4b0652165c2cc8d3d0ebe009433f91df8c32471279fca5f10953c8e0ba89871e4603b4090810d1c4600fc79f899b0ec2406456e807f18f633848ef8181095a12a42518129211a2f0c2638a1f089a145279fd087060a058c426882316ea20ac16c82dd067e349402c83711e7d477e63d8ce1238e06040948bc2a3bb09c415d51db860a058c70a51d9848a0fc28ebc2c1092e0aea791c84d02ea3c8c8eac7f113361d8456e896f23aa131c1b98377068a0b641c681370ba947565c88c6ea3a709cc5fe51d18fae2e6c4764d1d9a3a18828e7c6cd0ec1472e0c191cb191147360c290192397266436691c99aa238b42948598a38f144c28b841b0972116450f51c5800e252c5338a5b0ae61dcc43d90e91131470e00389eea3832f84451917d97962984874517786aa1282814c1b507e13e2e791884c9b1b237442d9028978f157c6d645cb8b96003a4c3c175178e44ec73e8ad71b022b7467087211b1a022c69e8f8b202e321c0c285990b2e20946668125024e03b400f85290aba24e44a98e2d0c8e261c080917d0e1136366c68175178e44ec73e8add19c21c840998ceb030201b404480ed08ea45dc8dfc84d068646f616c85d49b1b05d45e3913b1cfa2b5c6ad8add19c21c8442687f1104a247480b8f0d026a01b4044808b0b56060423a80ed1b1a18025e3c175178e39f456b8d8115ba338463d84c918fa1454551844707ea11942268f291a7a46f47969009001d46f673e8add19c2278c0998ceb1416060403f80c30906365a5e3c175178e44fa8ddc79b170946e636e871b15492f1e09984c5211a266c3b08c8915ba022c039896f18f633842898515030212ac252844d01da0dcc50c8345178d31f673e84c918f946de2e48644a36b1a1444350258af240928d9c4eb13f146c60f1830122bb27cc4d9417582ea36ee6dd8119076a064c0a8915d02b146be08c8192a10342046dd4ef58da63bd2899c19f0dbe09ba80dc15703253ba63688ee89ce322ac4854de38a8618020bad01b2332378c0ba8e71226545264058e66a267378c0ba91a69d1b064460b889082eb04640ba4cbba1ea06520bacde32292378c80d81751d1a12b465d84c908ca065c288806d012e30cc5268a51001e339462080bf21b61cbc0a2913305413d56855832882eb1be486d81970326025c7aa8174a35322ac486501b9bc6406c8d48e718226041c4488e70a35b0b9c6b051ab909a24745ef51a99bc6406c8d3c197032646966198890a27344e4113501b8232406a8c3c5791e6a40965a185d4a037378c8a4901b1976378c81290db028a317c26b87210dca1d6c56e89e301560a84117822d032e01b405784672059406e65d8de3204a436c408814509ae1c840cb819300da025c05780ad02ea))) (q (q (ReplayFast.packedGroup 6 0x2054637854322b203b409084ad240544168828e22a20f06d423b49d988720c62478c98711e205d4883884d0e3a1fc45ba891d0a864b0c3af8add15ae33846ad92c5242601b44ec52c3930e23c44268b750a864b0c7b052cb8d9a34ba964cd7b00c20ec2963c00b001a02ca962c5a30b521574347861f0d6616ac33385fca5873cb4493500b8a8a059c80552c1978649ba95fc461010e31fa95dc471036a105a939c4b70a320a8c0e58226a3d322a448351d59be2226a883cef911e323c40ba899b210a213426391070e3a3db43ae80ed15ba31ec55191d4a20f23c44c39085098e05d4426899b0baa441c2a192a50b9218c431a85a10b462d740368cc708ca2a8c5288a551882312c106875b03961c844e781210e0649ca4e7c2bb0582125c12648f1939e05d438e899b0eba23c442687d515ba33848f45275888e22828f4c37302ea2aae09b80ed030123c64e78987109a47c46788175133620e43cd87ad0f5e20ac40881370e3a1d7456e8ad712de356c31285ab155604841bb83730c02180c1a285410a8a41cc47882e50e8234bc1c68b2300da135c0f48ea891e30dcc8f48e9d038e49d41a088f1198d49d64b38bba95571c7440881370eba2b5c6ad86250c4e49d42d5806d008e168c2d385290a822d7403d86b30cfa1c242b8860314ce03b400385bb01a22aac514529194de15c293ac71d102204dc3ae8ad71ab618942d58add19c205f40768b28a3d3155c7df4f7d8652280456e4db58b8e34ac2fe81211c4615e43218dbd1ef9273e4c3884d0baa150c0ba8817139e33c44cd882b220e172431686310b4616840368927198e119c6da875b15ba278c0558ce1041e08340bd8253039603b4505927520ca38b26dac987109a441c2e485d50a8618b42d18cc7124e119c2d0806d0c6a18c4678882b02ea205c3f889cf13361c8438987191b6a03b47168e350cce003c384805924e936d60bd8997132a26645da8c691882350c10681cb24ea0aec115824d08fa36d2883c5d50a86441c3008e230af2409494885a11b7a199c7f992ba939f05d4094812f026604944c38cf1133621343f885d5102e1e0c2a1929f2576172431685a30b4201b44938cc71056119c4e78bc3194a47a43ad8add15a202ac61c820f041a072c93a917f033a13342698a1ea3d31c4c38c91e8939f01b409981250022003c02c82bb045649d407a819b04ce273c10751e99296257c52d86510a76195c42c86550d2647a493ac12116d249d28f4c95f0ca2067c8f492bd815628b295dc6011a0a15e471152b989ae243a95bccd9256a07746d252b599b2340c6d2887f12154ace47d92b19b4a216c46e52af93c22d92956ccab134206ba955c8dd10b2212a954cad30eb54a9e0928133240e191a952c5750c5a26b488352a392be4a868848760a53f150c31b92070c6216843339106a53b086c10b85a8a5371b34716529995aa1d82680cd010eb54a5e19482c50f324a5642a88a2a52721fc44e529181364092947c5750ca94a363a38852a517331c31685a2a18f150c8838e2d218e172466352898972144a943c125026a34946bd52859d2e1d7a941cd251a754a062618514a4ff03d45e1527d868a0dca93dc37324f30d141c65277915246543c288dca4eb0d8c1b952738baa3e1c7165271821641b2937c5170a26115422484bd143d49b62898517098612f422a8d26a4d746842e1518188b64602934cd2502ba35ea933c2bf12d607a4608525f897a497a932c1b504f1498e6dc800f036608a2930c24301d5497e22b8a1e97ff2ffc137525d86d20cfa5ffc5110546111c5ff525b86ae36e27eacd25073a3f5292cc37107e1495e4da81e0a4ab001c5e189af143e0784455887d1215494e00f8d18a4a30dcc1bb924f1a0e0d5416a82d92481493e7948f2d001d493622684bf0a29492e27a84fb07e13d267948f2d06e6003c1aa8f48a4930b5419d524790b63552922ce9d24873d0c1bb8f2706e60b640078d0706aa490657083f09a33346408051b5914246d42cb515d88ea04d47e183730a3e24cc1a284b710220a8c4878391009e21f421682ff22ba078291fd1c3060148f64fd8998a47722ac46e5239801e36e416b8342a46f24cc5e652358f0e16628f4c95f194a19444d9819f23d148ce4f482d2a4633694917c44d245b130428a522b8a2e144c22c844d245312ec6d24d9d8b2e36740c152278c4e18843e29124a44b08a45fe869303f1488e3bd8ea4a44329844fa521f8a3e09e412289f6a43b06cc6a64b2790b62c9a90dd069142d3c4e1518f1307e1486649989f8a42f11d428f495d81162572901c1370302320c5298ad70a2e144c3af876108b2113425c87171f97349c8844f698e3e04d47b44f238e1e1d7a6fcc7110eb134e627581e524052c9e22e88a2960737e47b8498782ea261c7918b03011634e45938fcb242213ac233837713f20dcc28f82c512660d54205871d07e21d7c20c8add15ae2b5450080ab1b0239fc192820d0b2e3924856805323614846045813723953f2e5938f23160634e44c392111f95484e3008f2d0ba52c9e5938ef8a42305d409b899b01163f4c499871d10221d5c1bb8add06e60b14500896f068a0ca41c68447096e147a593c1751606266c69c808b164e119c6c1c377058a0ca45cecb9d13fd2c9e0ba8b03133634e4791808b130e3f4c8f38933164e) (ReplayFast.packedGroup 6 0x38045278a4d10b21bac61a8c3911ba23848a488a715c61fb27bdc4ad026a1cbc2648811182a29346728c6918723984150838d071e392c487804f085208bc118822d114e21f41a98a031362254c51581e100f61bac862461991e2186437c81711ef54be65be876b0e7219540db8d4c8c33186477c4ec199560bbc4a5461982ea23c449e83a3026624c42648937182a05c430c8ec110994bbe4038e649d8329444fd8a4d18d21fc42ea838d068a0db416282d908c6022c194461982e24be4977417182ea23c449e83a3126224dc0768121021a388c0b88ec1261e186442653138de21d9c72a8227081a072230cc4ad12ba04d439784c90fe22dd43c1931108ca18642888e010cb240fa988cdb9060a0b6419f530f9d823be2986c73925fb028c32a51ab9b221d8c2c186469d8323c449e8937024212b40768175074624c42648b9f8266325a4adcec114a505c60ba83a312b604d447889310e5e05c449e8937024212b407684c9109a1fc45ba87830a8646ac35784650a223804375903e92b73be40b8c8f1127a24dc09084ad1c4603b40ba83a3126213240998513149e29345298bb519ca31a468d8c391906395c0bd806d12b6204439781711cc20e3c1c682a11c96072c173822f045a229c03583530aba281c3148a830b85256e478902520790e8e1d1895b173e04847168ef90c0621346bc8b750f2e0db41ab85d2973f256c1d18b9f11e224dc49e8175095a4bf47168529261a35fe0448d7ea61b150c71d52fd91e224f449b84ad173e11940ba80ed25fa4c2e0448c7ea61304ac6cb4619811212b42328511149a29445298c39188235446418e490b2205f430c9184a60f2b6443a5305886211e2981c9fb064d46ae711810d235601742d052fd92b604341d188f125fa1dac39e8655014646aa97ec8f11291256e1d188f1127a2e7c23281751262131c28a8a4d18d2256c09092fd1ef54c062a0894925a9256e478893d02ea2e7c2328931074624dc256895b2602022466a8f7aa6030e8c478895b127a05d45cf84651262131c28a8a4d18d24bf4977c8f1217a21324adc0ed25de256a97fc68310961b64361826aa5e315e497b8fbca5df23c449e8175173e119449884c70a2a294c6418ba30eca1cf409b865502f6028c04492df8a8216a24adce23007e043407688f1127a24dc2568175173e119449884c70a2a294c6418a511cfe31045268c69149e2ed41d1876b12b604dc408838f02f60e34173806d170601ec74a834108f210642188435078208ac132819d25be27bc7ff82fea5bf001c1a38a1892b705944e781cb041a02244a443a391e21be46c8876325be4bc41d18b9f11e24bbc0ba80890df224f449b84ad08ca072c1068c4112b54bbe47886f91b221d8c96f92f125de1d9c97f837306ae341c1aa85d3049a18045ef90dd05754bfe96f88f10ece364434e884d25ea2dd2978ce2303e64bc2977d2df11e21d8c6c886f902d2209497790a70c8e172434e837305764bce1aa824ca5bf23c449e89370df212b43b187671b222e7c0ba8931098e144c5278a4d14a62ed46348c8325e64b7c97ec137102249ea97dc8a70f82237a96fc84d11e224f449b86f902ea2e7c6c887670ec612b449884c70a26293c5da8a5319064bcc97c85d525be2e4297cc8f10ece36442ba884d25ef175497ac5430b414bce36680ed1c4617ec977826b03e604dc11582bb02f6015c03180890b492e7e4788b9f25e64bd40908b7d25aa1dac05181b71caa0aac13d52f591e22e7c97992f51c5a3a4c97b92d50a9a38ea97bc6ab1c3e0dda97ac8f1173e4bcc970810d1c46079497a876525aa028c72a81bd0cee34942fe85d31a0e247496452f59c4607945cf92f0a5e71be46c8876303d24bc41d1c37306ae0d5412682bb07460f02978c10d1c46058c16082bb09e209325cfc8f1173e1be409092e11f020dca749c6af0a824b525cfc8f1127a24c42638175126e30545268a5318d2346c6418e9325c204dc408838d068a4bc40c080ed1c5a180c1b685ab1c3e18943348b9ea5e323c435792d50ed6028c2a0870f166e17f42ae85ab0c513a4e42688f1127a24c42638175126e30545298c83149a31a43f88e93026e3f061c683451f813a4e4788d910ec6175474992df05b20ddc977ce230bf205942c18d04a5bf23c449e8931098e05d449b8c1514a227ec256846301160ca4162837711e21d8c0768e2302ca4b7a749c5750a863a4a859c54d21654bb65be8fa2a5d72e8c3b652e998f6143a0e9c95f03a6349a973c0391ca94b9609a84c9192f325c0c04d7f88ca35fc28b52e3824a04cc5d18644a5bf293c5da92e3088e255496f52d985760b0424b92d886370cfc1a1843306354b8e5288c41149e2ed436686f91b2209ac11582bb039608340f452e196fa36c296fc6cd0df236443b3826f03d206646db52dd8e761dba96dc8a711bd4b6615d864104994b5e45486bd11bd4b567d0876aa5a7229c48651c3a3860bfa859ce2d0bfa03742e9503da16640f485052d18d5e1dc234cc06d1706021c3b886f91b221bc46b986990d2a44e4967c5450b494b366b9873d1b2240ea89fd01709fa35ec1d8812505ce25b64b68182930f47bc3b048f191e2261c89f52c582d23b9a961c1691dc9484e09281331dc9261e4c3884ca4071cdc8acca2b1595261e0ba898711e233c4499892b17de)) (q (ReplayFast.packedGroup 6 0x90c15d53818fe233ba86cc09721b1313e9a384c7189d482e0f18e07135e06840034585a41619542a7854d0b0a003a805c4611d312bde300900b15ed4dfe0b3800ea6fb479456b537b9caa06cc0a853798afa025c2d353778366395257cc14f15f14dd6454823115514dce337870896531c840998d2e95ef2ca457b4db58aee15e400785451b6a1e04171870926e319c43cc536f8b9218049b1c66f0ca909460b8825117b9418e0b090629eeb4d1c263817107464d8c6278f7484a305c412883d6a2f745ec433536d80da328a128c251268e131c0b883d123c3118c30c8aa302524782905c5810b063eee9058780989f05c436687611f762b72128d347105605c442483a3189e180c2d5825126c60f5a2e5c57b0afa172c3c0536982a2079415d536390221c7426381370c4a2a6c7ddcc7b15460f42128ce2d0a86151430190e5098e2e8487385c90aea003c91984650a2a29345288a5319ca3104641825126d2021c9b1820f02f6094c4d292071f754da62ba90f5012e191c34685a684a3150c3c08b41061a0942627d347098e05c436693690e3a0f446278aa2a6d7305c0a85369a68e20ac4d686cd02e20e8c87284c710920f445518a55189643ac2ba92070c8e18fc0af81650bea171c00785a10b4600b434983751712125424d83c0a6cf01b42d3536583e60b029b1c137254e171c2bb8780a54f04dc95353619cfe46429afc87b19b14d7645588a914414d6e454890aa6b315d4323863f01c605ac2fa80570b454d5e0368c86a35313348d4535595ba1d5a70ec6a71c394d4e5ae907ca1c308bc26582a0a16715f42d24a5da07635cc39d8d9094af21ec43f83008fdb297429f463d99b22caa1d1c7ed14ae18f41d186f719de2fbc637881521664d3c870535180fe2f0a9a7cec50eda1dc439d86b487470e8c952534d811a40b2952c3d702e10e8e87080ed02e24d1c1e883a30241438652b90e119dd464e42b88daa1c318f495287ed14ae31bc40d85431ae61cec4a48f988c7b295c3f6863d184b1bdc477876d184a1dc2867c6f716e2433c3b6463d94ae33bc0b883d70c7a43849a3934d095a0482870c63d0fda295c0b88d73268e2f740908f7b1f42028c3788bac8c7b388c41281710fda295c07690a521c204940b2863d09ae1db436686f91b221a941e883d508ce12b47189193207d4d36076817112ba4cac1e3534b9be624344878e670dd622ac43f877904de06a46935349825e45b60948ca4a1c342948b690a50eda43843478d90a53f1ce4429529583e601aa3f6c1710fda0f5a8c3ce7f252943fe5ee81708fdb05c43f68bdc9f0f208c6774d6d91ba226c43d8d02979304dc7c381808fdb295c5f387ed17924d1a3f6c12102e20f4407693471ada1fb409b8181133231040438461257e4064130820e8fdb35b40768f6d021a249c52b8cef102a1fb26b6ca57268e4a9426391871ada2f9a812c2a3039a43fa6b6ca5701da11840438e230a2a15e45298c8302f604946b68cef0baa409494f805925b14a965f78a5719dd461e9a384c714ae04347118927230e1c849528f67189e30529a3c3d502e14d163a48d98a68733bc637881b0a86168c9a0c5a90d1e162287ed0fd0ae54a9667785d50a864a942d1505b88a2416a885d10b0a454cfe24f824ca217442c4fb533d97de33ba99dd20705754ce63a48654a30f05948c34c8f9caa323c0fc533792d609c499acb5d1ca9461e04d9186a66739fc4504a5782e2295c5ee530f988e2a8a8d5c16303ca46aa919c09b0d4e15f42d351ab96ba395414181b51a493f4642c88a294af05c4076811907aa048452b81371fa224c449b84c726413f4652b811901da4c3c08c817107aa048452b813701da06046418a531d1738cc1e84a57823205c41ea81211c460f4442480ed14ae24c449b8463098e12b42878a5114a631044fd8e7f19063a2c0bd806d011640f2745c03f024a04cc09491ab1f7a4b842bc8087231e460c5f08bc324660ca252bc11902e20f54711836b07a203b452b892b098e2f245518579149a294c61c8c831d1605ec03680871fa13a2e2bc892b02e2212409292a71d7a190c37e85411ef219ac2e385a311da1e6402d88a50f023a2c4854a57823205c41ea81211c460f4442480ed1ece12b44158bc91c6215e45298a551906312c998817b00da168c3ad85f714ad4cc6092813322cd4cbe0f286af26264cb674985a8a657131c09b8c96a6532df411353278abe21f4313890f264b2a645b2532397c2410a990c95b18294c7e6f9931d901a2f2a98dc6f926332df43b553178bf21daa98ac1e51ca94c3e7b6892aa32f01fc65251378e32212a65ec46119793e1e6418ad717513e0633587989ee71e0c3c04be39ee61d7a571c8590cc923c659a889c9073022c80c47ed96ba2f7a0b8c17119e10e8e256895c82eb1d0c89b876c82e323c40b887ed0df238b40ba83a28c33022c5f143a3909a3e1c5ba417591e224c430c881102ea24f40b887ed0df2180c2d583a30e5e132441c84650a2a293468d8f0c907305d4478893d074624c426481710c321fb437c8e2d0c0620444268ae31af220e43d6912b24a23e048cb52518d5e155c2d34ae3826a2a8c5268c6924f51fb60ba88f1127a24c449b83a30c323dec0b8884d24a205d4478893d126224dc1d186191ef62dd43c187f1095a1cbc26484631546) (q (ReplayFast.packedGroup 6 0x5ec17580ef01ea3294978d3af1095466e2c2909d129242845ef80571731450e12883a315b605c49a386031c5a2e842e4858508c62e8c97080870eda21244988fbd098e003c5518551171b29444fd8e7f171a1e0256dc17115b60f427c2d38107192b6e0b88bdd1f0a2b6c09a9347098a18641288d91268e1bdc37c8f8515b63dec39d92f6999730d45da8e5704d609bc117822d275a2f0c47088dd1692332a56dc17107a205c45ee934704a21be437b84ad1c62294c6418a511cfe27ec6208a4d19ca118c6c88f8515b619f409984c525e2022c193905b1fa205ec17580ef01ea2f0c6528b2d1366212c11882a105361c9c8a181e09f0b05c41e881711f0a2f7289ac73d22693e169a384632336094437c86f7095a3e141288d910e7a4bde56d8d72a3374c4c1288d910e7a2b6c8cd882502d2191c34790a4a3374d1c12886f90dee12b47188a511cfe27ec62084631b222b6c33e92f101160c9c82d82eb25ee05d410691432336078a97bd34704a21be437b84ad1c6229444fd8d9115b64bc4045846306520b1473f8fd120b6293c61a867d0d9a37bc3c492f71ad934ae69582d2a5ef21541288d910e7a4bc45288d5119de17543cc85510a5217d42ca855d1a0a419e0b29066a5e309444a4857525ee33ba56dd34704a21be437b817112622b6c9788f7b17b94bc60b882510df21bdc498934715b61d8c4248d9121fe0f440c38a53190629444fd8a4d18d2293c61a84c9095a118c33e86cd26b204cc045832720b637bc630880725f60e3256dd34704a21be437b84ad02e22b6c989846325e2022c7128bdca6270f440b852f195b609444988171268e2f7437c86f7095a38c45298c8314a227ec5268c69149e30d42318d910cfa1b342638811026e0c541c6838f1bde4bec978808718c14bc66c886f903d24bbc0368c60a5df1d9c37c8c17262531860bd832901de03d43c48e6495b705c487f83d104a236443b3876325e2022c9a384630df21bdc2568e3114a227ec19482c51cfe3f441938a53190631045268c39149e30d4498867d0d9a131c82d82eb05da37bc3c48d6d1a06215442d8c6115b6066c10682d325cf078c695c9b513d131861288d910ece1d8c978808b126205c442486f9074607a469585f5214e31840b290dd25ce003a695c2e70746180469587990b921e044e785810f6e049443c817b121203bc07a92eea5e305c4424825125e215d45cc85a0a7631cfc3b653af8db24dd63939374a68b13f49a253ad8cc6101c68f53ab99c2060a942c023194d09460b8825107ad48460cd8ca4862b12fc174838e84a30c54128892b242233ba8e5c749250a4e8a8a6d14d1f350c560b883d7062a05c48e5934707a22f7404581370306266473f8c8314a62b5c2318e3127531d8446a88a2a74f347c1198ca6a3974e9c18a8251074605c41e88bdd0116472c092813324261d2c2e385c91dd615742c285971c5a35443669298a393472452853a782e248441eb53a5976e38c29d1d385031d4e860f482baa73f32cc718521184a2208c5f7831502e20e8c90883d0a73b07941e0539b90b2108218ac171062a2f729ccd2970f014e5634e86930b414a160f4937aa08b0a84745c22b04fd37fe4078cd8989b41142d4431582e20c541eb481b82a202b40c7481581de4a8a18ac251103624ac18a8137074633bc6378543102a38b25e4c4652509206e40d8315026e09441d18171179238b42a08545189a37fc1e88ae71d162edc8a84e8ba6723a2a835c4650a2d37fe0b8881b062a094462683a30e1e1c7c38b83d11bfe3a2e32a923320d649926ffc463026e021c83281831c4a47bc64184ab094a294c9268d26989b2ea46268e8a9793206c18a813702e21b345e48d2f0eba01b456e8c7b19c206040098e8b20e60f44832807122a207a491986a71a324ddc6ff4bc98d9a206c18a813704a20e8c0b8870f0e3e1c5c5e4907307a241940f486a724ca09cc9a1c243254b249c72a526583d20f04932924aa0cb021c644501584e639526dacb7f24960f025e4c4ad179203bc07a83d108c638c47128a5500e2312c4af8986902b1b3412883a302e2212463788150a8618042e9800d268601b46444315a54a09445f78cef125609445f783a3062a180c7168ba10b9215042a285430b0a195400787810e8a22243db80611dd50c5612883a3062a1d1432a85410cce1bfe300862b0b410c561288bef0746405418a8cc7168215d42bc9073001e419460b4315874609445f790151b6a41cc37f93590aea30fc77585f50b8e05942d185a1001e00b434893950f021edc18a83ef09f64e5e4608928a72b1e6443a83ed171136d61288bef1b6a18fc2fa87090cce168280ac5c926de4d64630481b82e20f7c9ca813710352e2e6d086971241206e9ca817107be0f6c1288933074633bc63788151036150c30085d31716002c00680e7268602cc0368b5d0b423e6434e8695202a0aea9cac25112664cf2128c17104a22f720a1c14305d60e3a9bdc18926f53dd62878a511cfe2f847e88e0084a305c41eb8f7504a14e4e83a88c29eef1b3468d8f76a723346c9c7cad10ebd4e36122827ea717364c1f853898b92308a128c25125491d561d18e2d11de1e4c3aa538787da230c47551e180e6313e097818284a3313c12883a302e238b467785d50a864d1c1e884c723c14e160f48c232707) (ReplayFast.packedGroup 6 0x3c9c32a867d19363f8c09b88111eda0e34076927c9fc73f8c036904899371c840998a0b0546120c64d5049a40e07a49c18bfd001e09cc0b282ba9fc71b346758c89240e07a40929383057636e48e94ce3a3c203e42518185030201fc8b68da499bb2bcc0b886cd209202243b08add15ae33846ad8d8119ba1c7409b88110c4a3f8c0be4cdd8d9a05c457990490ec22b5c6c08add19c202ac4f1808922ba1c8409984d719ba282c151817d20a2094c0e680f701e2083c652845f1b4a338c2cc515d8d9a05c457989390e160f54824915d0ec22b7467080ab011221341ea88170baa0b646a5836f06ee05f406d8f4b04ea04941b191ff09c247d28aec08908ce360e80c80ed1b0541260b889390e160f545798c550d621b34824871d026e20443ab8add15ae2b444b789e319c2356c6c08c390c4a189c2d685b10abe15842b18bf5278611d428f93b724e6457404c8f4aa76f466c9db53c381161662824c3d515e621340b889390e160f5462a86b10d9a1fc440b85d50f064f0c390813309ae39f45698add15a2278c6708c3914160a8c6f981cb0a562b8c0cc8253209239529e1d19b276e14644fb93bf240e22f4338866f0ce612843cc836904f14efe1e0939d04264c4a933c089203148ce389871915493ae675c833c8d63199c3584af382e21b34579926710562394919876115ba31ec6708bdd277a20945ba93bf0e02426432a867d278a0b6466393c2a78b1d8456e80ab18f6119404390651546083c1068e9b02620ffc6fa53bf81f24efc16c836f06ee1e641ab8035024548ce933882b15e61b345ee93c50e0242645ae8655124e21342d4923316ea152c0074ef997ba3be29e2cbdd02e203e49de882516ea1c743ae8add18f633849df855705b24f0e1b793c187420cfa9dfc4631546145c0c08185098612f4254812b026201f46cb53bd97ba21329b1c0330245499e5798171079624e462a9267268e3be41e5884d103e4d8c7cc526782e224e43858c5515e60f2c77c871d1e86249c366884d0fe2207c5ba9267026a1d7456b8d5b0c4e15742d1879706de0d541d291eca4cf2d74275919b1f32499c2a5907b82ba41ea9ddc3cb1df12bce3668af3098e4eec38e813710221d746978add00da25bc63d838f1546145417383d11f114eee36684c723e232cc991538382be4e0a991caa30a2a0f442ab8447237d47c62328cb495e705c436689390e164c8c8208811026e1c7462a83d5109a47c457993470ebe2b5c6ad86270aba285433785a0a083204409b871d09ae1d7456e8ad715a2278c6ad8c391cbe0a8478686272352243c34380510b5a16c443d917495e71c2c5ae919b276e146423a8af324ce3d2c08d8dbd03ca018c8205323a6464ee61ea884ca76f147c50b81b504f204246d953b593fa2ce29d9c07117854e1e3ab8e8117c123d647a88d8a6b32164552532382e224e438586cd0fe2212440b85d50f064c8c390813309ae1d7456e8ad112de278c6708c3905420a8c4868df3121e46a445388a90c9621ec43f8ac3155e271c4d789ef047e001407880cf03c205f41c8808705fd4c8e3858c550d9a4c8c9a3896705b20ddc7a58fb78af202742d349678ec22b740558467010e083c80c819901da09e44b38fb706e54d1e33386b2a6471c2c90f932302ca057c7a5837705c6003a991cb5d23360afc15d8a1703ca06d4989cf4b04f14c0622882e910fe260a90fd2070c6e2d742a385a0a33709d41398245243e27dc1548db6a287286c4fe905aa24711841944adb858a0dd23aac0f5206d1aa65be876e8c53308c5be876b0c66063a1d1c2510d521dc2128cfa11ae505c60b883d702e20f44314825122862b6c1d191230eaa18a49a3919b02e1448e8918e2c8c5305c431483d0a5f70bfc11f89cb13e93dee7d1876d0d523e82314c17117ba09449a391430eaa2b6c1d18e2d0c0616ac97d84c71ef62a8c9808629149a1cbc4758c39114a392a97dc3a304a244868908e2c9ef7150c2a08f7b11d61f5c477938710ed450e0b883d10eaa450c128817112624d1c8cdcbdd026e131c30c514382e2450c1e8517f80be003a8a1d14304a20e8c56d81711c5a180c2d5893712621d549a38bdd0c5304dc2638811260245443978a4d19ca31a468d8c391bc2050c1c68629121e392c8d49149019e1a144549174a28705c41e88251126e4d1c1d18adb02e238b4498875517ba3dee2568e3114a6320c5288e7f1882293461c8c6908c604dc26388111ef60c540a18e93010e05ec07780f5194a26cc5f0820d22fe43fe34181e28eab4c4c3aa90fe9e372df43b587391e3619527c2c5851c591d569a3846315b6450c262875523363e1455152f79ea20dd27c2c3a304a22bd40458133149a29445298c6913f6320c193832902f60bac00e8d19018a3e128cdc755268e450c262813304a20e8c56d81710c0617245d08e2d08c62124498893722a2466c5268a5114a6022c6728c6913f639fc641832706523f440bd82eb003a346406280c3071a0a84403872726451d5656d92f70eaa2b6c9a383a304a24bdc57a808b228604cc30185ab08c612b428b8a4f14a2294c4fd8e7f19060c9c0bd82eb01de03d4652933d25e33f4485692f0a5ef450c099934704a20e8c56d81710c0617242d58ba11c5a118c4248931126e45445278a5114a627ec73f8c832336022c85683271fa2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37ac2b48a330526189aa24c3df02e2513c49c89330dc21c843ad8ad115aa39fca248c3910f621343f892b9104951464a68268a89330e443d87211016351448384d5099e22a45a785692891513e1ef8cf09d073a0c3af544d8fd61f8c3bc544b8fd61f8c66c8daf109608c454f88cd1cad51260e88a32a85709aca15826ea88f03c40be54458266060aa20cc550d6150f62678a1ea8670f549ffc9331b9943ee036808d010a01e4045846327fe50cca1b817112720f7c49986e108a21174a1e875715ae2b446ad8c39288243eaa21ccab1b4a268465285b101e617ac295858d035e1884064826ca1f7022c03690faa88305c47ef943f902246a46d28ca5027a16c4312543d8e421c74a1dc159032950e61a2836ea86322440a99430a86f022c231806d286e0f2487dd0fb1d233a440ca5437a7fe0234045846307a63f7c0b990fb10061c7c08c81150dc643caa1ac8450dca3432a19c08b08c6111c1e98526a86306e49124f3187d610ec798542fa0e63532a16cb0d108d50ae1fc894ca84b0e3c67dccfb10894ffe22393ff011a01b499453ff811a2df49ff4faf87923eba9ffc08d0116118c036844704524ffc01883d321f54ffe046806d088e08a403c808527fe07a458d845108ba4ff29ffc45108ba0234231806d088e08a49ff81bd0caa07b4007808b07a601b4a1580d721f54ffe046808b08c601b4223822900f20214a1281b727fe1952a12c447045207243298673284a1dac3a990f528570f4c0ca54298abe509e43e8a32a84b24d42748522a7fb079c0f293fc8497003c12581e4a84707a432a54218dda1fa442385ef151f2a3c58a541fa5aa07a46c8541d8992131c0ab4ce78536339c60a541b8e2e1d7aa0cc3bf03193f9e0828fe695fb07941538afca82f2ed45ea826f0bd614ac0d7541582ae06344b5810502224822a09c2e306ed4da613f8eb7021e4da2a08c48d019e365aa07c11504fd50363b08bd70bd5502e262814505414ffe0f681ef27fd502638d875ea80f03045e0540584d2500e28989d514a92ece5d9875ca8031c8438f8bee987f247c3eb8c3ea7ff06d40d993fd87e2003c23e80bf1b2d4fee3cf832906461074029857310060c029fccc230296045c9fc924b036a29f4839874927094fe612182bf12d61d24108907314f94fde35b86590ca14d3e496934f14b94d963a49364a7eb3b3c6d953f3925631bc47788690ca94fc66708c7b030a0604915807300fe2e2e0938ca492b7256c28b489592422e2c44a53ef824a03e4726ce4d108d4fb627683c30a414fae40087ff02d14fa632f889aa7cf07a410d93e5980e1da29f1c7f110814f8623d840f11dd4f7e3be8b9b11dd4f76122827d0366084c83d896aa7b7057400753d996ba08a29ebcd0d10894f563718760a7a7197410753d190aa23ba9e7c16905814f3636f8760a7972e8c15f4df78852013c6fb4dc3841a3524214804f1b854f263418e068d2f1a5c34f82c0a78f1c3c3ae526987de0fb4006815d06c249a478283aea78b06040c28041029201ec4c7c953131d4ede3ff90f0a2db119c8b6538b8af2003a93ec06d1e0149ce3388876838b21b40e28416a3db01bc03d8bc2a2db021c0c2820d1e4731044cc41c38332070a66ec7f121e12bf67f38190861f45b41de830f21061fc42758afd075e211458b8a0105ce147c2238321058a0dba189c9fb058a0c7a187cafd22da0ef4275835506ae47b4187831313f20ef449d892f19ba385417383111a96326a66ec7f110621c748784313861e1dec27583bd06aa2bf4683835722da147c1898e150fe23c8c007874106ee49f41f8840f19ba0652791c1111c6a0642189c3130622003c08883769c5707dc160430f89d60ef41aa91ed1a0e0d5c57e916d0f0249cc70a82e7061e0ddc9c5831900ca3c8c71581149e4747b42338087064e27fc62589f905823c8c49d4c9b88ce021c64d8326a7170ef427584330a3d0c3e1ab835505c20b8c1f8830f001d49ce683835706aa2bf48b683bd09d61fc493983f124fa0ddc1628193108a2c5c500851f088e27dc0438328a4fb03b428f89f7086a25ac781824d022949ce3f8878110d60b841bb80ed0a3e27dc7818111001e337428f89f701da1fc4781819499bb01644b589f9125e230c126827511d92bf68b683bd09d62bf466e83bd09d60ebc8418cdf060e0c1400791ff0f021f4475a938aa3ff0b641b74cdd877a0b5c1b784eb05ae47d401491ff19be474c01883551a0e0e841f8878110d633728ffc3bd1e8e0eba8fac3bd06ed474e18383bd067d466e036833ea2db05a41de84eb13f224ec497915d9a121c745c0cb8116293f8e04381829bdb24ec4fc4cdda5062eec4104c9b93fe38440c24c1189922a8a385c1cf039a370a13bcc9b15e605c436683cb12723154385827701121d8456e8ad7015633846ad8d8127761c746088cdd026a37b40be80ed1f15337638e808909d6147c223820d03960a0c5b481251bda2eea13bcaf302e224e462a86b10e16326c1e586cd19ba1c743ab8add15ae33846ad8d811e8630447f1813504ee37b604593c30b2e39240be852f0a5a14ac2b18ded01e22f0c4028bca9fc713ac9db919b277d337664d93ba84ef11d47c582771b65326e57981710d9a337441584c70ec247c456e896f18f6278c6708aa30a2a493428991e1088e11641e88ce30e02) (ReplayFast.packedGroup 6 0x1246cbc0f11b2d52fe2d3802f0b4152f6495933ca977083414a81829eaf1e547ab54b988aa12a428854b78a2a144c224845509063692a5ac181030603c4a59c071194952c636d875ca95f1c84a56c223176f2edc55154ab8366002c0048c231d6e489413c83ef049d2af655e8b24a95312b4a53c11506e5529603c9034a947187c312804d0ae152864338aa50f161e142d685e8a93f0d541f8549da1ea063a91bc223246e24aca4cc4c9248b491455154978b46169c33486b30d1a36fa91bc171246e401ca4b871f28021c3c11183d702e24544551815b096e35ec32280e91a0e1742a4bd0070446525c1eb84ad022a12ac41581710dc2118ca4c864f0eba2b7456a8a0118f639fc551837711420b148aa87a5064152668038223292e0f5c2568115094a12ac0b886e108c61d7456e8ad5140231ec73f91511546130450f8a191fa20ddc4f788a1154a0b14440832106520114180549782e2088c23192370a2d52461eb8fdea8c73d0c61150078446118c803892b2777132428a924594aa41066258e7ca00f088c2318171200e410414c8515246f29546258ffaa08305c48208add1ff544ee2558a1ea08305c41118ce118f60eac0c08183154638c40788071098212ec2558d96a00f05c437082230eba2b746708c7b154638c426084bb0956287c6d283ab171634bc0c080711fb703c45e143ab80fa03dc0c24277934e3e6a111ca772776088c13b83ab1e8f24e484343ab844609dc1d5893319b50eae11183ab1eba05c453b946304ee3c4c3908d8715ba33840be806d079649147a583051e8e3c42789c3cb01da49121d5c1710dc209dc11183cb14ee11bc1d5852112661c84789806d1a5d3c4e13b846f04460f2c74343ab82e229dc11183cb04ee11bc37084ed0e4234bc03683410756213213bc2230796518c53b817104ee3f6c49c8d8715ba278c820806d010e401c076837306aa27dc28f84b709ca3c4a820c6e11a5d3f6e1118759879633c213bc3cb246d088e53b94970eb2088c0448c8884470f5489d875914ee05c4111946301da0f541bb949704ee526440884d70e4239f48208ad124e630e47ed427789ae1c84a3183d506ee29dc67882771cfa2b7456889e31872282c115827b082200dc0e386572921526e0439444a91727e4293843129155266a318a7702e2410449c475994ee05c4111946328661c84a4b875915ba33847e1893901da1c843ac8add13c6282c115949384fe09e4382c1b70e09514e6b289988447524c53b949928a6021c1115453a8a629dc0be8c8315ae525c3ac5453a926514a50dc1cf09a2114c50d4fd7889e3f5aa4cd493286532e6067848d1971525e1ea899aa92b40340c05493a01a3dc453b5491909a42143f885d50f0637caa46cca512be26cc542948d03c1518ea318a77277704cc09a93baa8c7518c3908a7702e203e4a47c6e3200950f626a943c971704b45c5548d9a8620442e2548b892a141a53ac0f90dc629d2a44c52f0b31521e1ab836ea90b04b4a41c07302f9520620881c886bb0d74250547fa4e60dbaa3ec93928f70f6c678547980da0d0aa3ac5730a5a164aa39c71f0eb951be38a875ca8d32fbc5e65463926633c44998a7702e203e4371946319062b5c3ac871f2679518e7b883caa8ab05c407c86e32031514ea00893319dd088e1ed8222a897341c6bd54498816103c1b7837711ce036c7a853ff80ee40b29bac7d9118549ce47388eb08261e549394a7794ee24e4a274a77a892514ca34946f02e21b8c9ff937528aa2b4c56e8ad5176a278c4b78e7f14ee114c22f944b289a349c11784cf094e09a40ff829ea89705c461a845308be119c22383df23f6129c69394632896236444b9472a897129c45488a71192512c3bc5463815e21348df834106861fc417382d916ea135c0a2838ea89714b47a0819f15c529dea24945328d251bc9ba93ff07be111c0b8945515a62b744f18ad728ea36045da8ad10dc6518c03685970b3214ac7ef8a770abe1794a25546397aa065c0ca80ed01ae049408890f51122003c26b90e1102200fc15194631f6a107ca3bcd27289951d60568197032a2d748bfc229044e035c018917ea8df05c43718d00a6eb51249ff945328d20f7c0b886e328aa2b4c56a8e7f17c230d45da817126ea51bca3a889d10fe21343f8890d1be622ac69384af035247ec13785e515c551d642c94711be54dd661a8171289a1de445388d910b24dd4328887d28e7241ca38c7f110994dd62d99374a8df13542678d27095e216ca36c8dd28d723dc44e5463986a0fe41fa80b128c637caa34c3df28cf04541bb8bb106e5519646988a2a8c714ac57154618c36165a55cc8a70fc62ae2a2fd44d0ef2229c55cc5af100a2ae25d8c1970326015c0168bb0a8bb06540c980971d6d516e86d8eb7012e05540ca5459900e37ca8fdc0b111be47ec47054578eae4e1c5688ad5187239fc7e88df2a8a3117c229820328a1514e1ef913aa8930f7c91bc721280248da9ffd44907be514c43d93fea8a751241ef93ff02e2514c5688b311b0e0f7c49c92750a4d5156371875aa8a7512461c945312723ebc40692b8a8a705c43708757187251241ef8ad715aa360473f945328aa243c406879f02b606540368597015951561ef84b709ae056c41290211af6036c81154539872346c405890f120e135426788a91132)) (q (ReplayFast.packedGroup 6 0x38494f5213838233c426383b5264629546258d31a46e05cc4cd8760876b070442684c700522dcc5518a4d076a29425b9c06d010e43d40c88105200d0ed663481c119e231044fd8d31076a48dc7f543b5805243d42ea8783038233c43f88463098e05c449b8ae5095a30543768a4f176a30d480380bf020a0ed45b983b305d237bc3f18e6501f640da803d0f521b20652698c4c7038200a40b894bf1a622e8c803800f0af205946df50078382131c69885d5258e2524775cef10b4d34c64cd94da96e70e2418f83451a6129f607c84ad1bad07061ea8b7307ae05c45f781c114fa03e47758c8314a6535c6774eeb97de00a40c08185024a04cc998921300da1d2c00785cd1dd62d742ba85770b5219542a3878094fb2fbc1eb8a7d261a401c677530d87aa2fbc53e80290e964c3455184b71d3e003c8b3c16522cd3a7e0af8e9ea61b295462581711ff652f25b9c3d508c607041eb802902e2131c5b98aa314a6320ca5794c316ba131c99e85a70b424c34493855b0cee19bc767533d8af2003c7a594c104864cf42d482790cee156aa61c4c70dc6536aa60c10917264cf60369445048609fc13c82110ce6481c9c1530d8b4e168403689270a8e37a4a22920701da03e412193831b1b084413c4b7383821abc99e930d07aa2dcc1ee81c114fa12b41eb817101f21bb42318cef2992293c5da826f14a6320c61a86af00521e0450a8579001e02fc1af85cd25c61f740bd88a500fa01c46c64a7d8d5e00a49868a150af215d40078f4b0caa06dc05186f5191e29f250aca1502e14c360b8877d1de2169c9868b869de315d497e8ef0a67b212482a83d703821abc4248285026617541ea84c702e203e49918a53190605ec0368ef10b4d0a165d1876e83830f541eb802902e2021c23081c1050a2fbc2ea88171092131c99e905501f21454a5f8a531746320c0bd81251a0a25242d392c70ba152fe263941388c214545298c8329354cf62bc80b31de13d8643e8683121d3bc64a48b93972616a2142c1c107aa11841eb8087005205c467789371262131c28a8a5319062dcc77885790aea003c05989490caa16a433b866f0a8e1e041af85cd0fba4b8c142817b093e03b407c827a9de30f5c0e089490b4e168496380a321ba195439c864696e705c43bd8577129228562d380a3142907060e083d702e20f54230808716e63bc407b90189de30f5c04394c296e70f5c0b883d50dc21b6c3678cef1256131c28a8de914a2294c52a80f729cd07061eb817107aa11840438bef1092131c28a8de914a2294c07b80f11cfe320c0c1812f194a070436686e10db61b3c477884b10aa53120e0c087298100a60b88011005215dca5f81c10dc63be45b98ef11ec20f5c1ea80f9010e1184a618de9098e2fba7b0c0290aee3be47788b7302e252fc0e086e3282603b4a6a81109de3002c0048cc707a20b5c18d4b73805215dc77c800b0012249c7b08b7307a20c6a5b9c00b124e2dcc01a85a90d5a3d8477c933d277242141ea85d5102e1e6443a83ed1de14cf6a5f81c102e21b8c3b08add18f63be4a6d84630a2e12b499e4b73805215d4a658b72a9af38cc4954b73838205c4a0983d701f252fc1ea83d117ba3d8400589270dc62dcc25694db267b131ca5e4f618016249c01d8f60838300a400581c1124e535c7b041c180123d2ca0983d117ba52fca75933d281a0702a75c0091e96504c1e894bf246e0702a09c84d28261752a73c0f11882320c625820d03061d7c34194e6a9bb0f4479354c3909a530c1e841c1a9ba00a4a5f857502e2417c37081c10caa52fc008800b0a92199c33885a900da331c01687990baa530aa71c6370c76538aa74c4610a2d07060048f4b03823532a73c12f1781070601485750381417e0048f4b1d12417a0e0c1c10ca953962328514a9c70aec21d82bea9c30aec15f843b03ed537e1ed91e2a9bb00246198eb71945536e6598aa2a9b30a9c13c54d78aea532aa68c82529a12e7e2628b9e80ab073403a82eb027e015253bca7707be50eaa6ac0872031534e036901896e700f40cc8b72a9a30f1c42654cf9292525ea4b8654a99b249c35785a8a98b21f444e54bf805215d44a486550a92028c2d454978dea1daa60fcc1f11bd0ede1db8a4e9f0324f44aa8171095a1bb4a648a4f14a2294c5da8c41190609ac106817b04560a1c0e58125057500a6a5f802912910f7649b8cee8053531401494bf02e20f742ea854b0b4601b4619802d1f02525c09294c71911525e0b8800b1b7d503611184c5295d3e063468f810ca90f76a5f940d18660f742d194cd0c8d5036a628029297e00440058171281a2d74a4b806d198e531ca6154c5807200ac2d143dd82b22134677923707b950360148011001650342d1806d014e331c677817129861b8437194d11255503601494cf0c7e16ac0b894c5297e14a42a585490f021f5c6778b5d0caa1a44a0694d1126624ac49486e1096e47c2a68caf31a9900a601480350b45533ea5f8b5d024a1c3ca5f800b299a168c5738cc6a99b1a34a65c5490ca95316a5f81710efe2074a6285a30a923afc32a540d8dc603e4a0654c5a97e002c03680a7198e30cc0158029298a2522a64cd9b126d53160b894c5298f1b8c75054c5903a0044a61c171277253063b08add18f602ac6708461041e083428a8517191206141ff842508fe) (ReplayFast.packedGroup 6 0x4ac607c80ed0d4e3ca41dd8fc91b3a34ec1f8812519be4d5c1a08bc908d93d266ce8c869e530eec74e92271e923ca4618cf5d17c92c2607c8d9d161205c43f286e518612c2607c81711b3a1b943ae8ad718b62b744f18ce115a630d407a80ef161204cc87081832562210c40090ed0fee1ff45e18cd900862d1c14e823104ae22d446f52b181f203bc07a81711b3a2c2409986e50eba2b74670818313c643845698c350fbe4ecc40090ed0ffa2f0c66c8043168e0a74151823104ae134445a92b0a76754040b84f158c02150c8804b0981f23674372875d15ba31ec67086a707762c242568c15030e145c25b84471e2a20bc41982d928f233a278ac3bb244e3c52584c0f90d4e2c248fe8170a71f111c5dd847508fa40b288ed11d1f922eea88ec3bb1d3a3d74913911d06e54b6e3ef92daa23b0eec1d38357271e0b5c88e800ea71f0eec19e51fd927e1d32584c6a7077603e40768b09105e0b64913836d06aa3c92584c4ed0d4e0eec07c80ed16123a749138ff91932341c5dd91fd244e32641f88bbb077613b4445911b249d489e1dd8305249d47f68fe878096130eec58451458542109414e4f7d8f764512699c39f06d92c161dd8e9c8d4f367407c817101ea03bc07694fb0d4e1b94a80875d15ba2b5c6708a0118b62c145cc8d2129fe252c4af89e515de1fcc3fc877895df0ef40b88b9909da34cc036808b010e211c3dd87790f361fec5a88af71af6385457785c90b8e0d5418c800f11822d742208545125218ac2d24d3389da0ef40c181251c2a0b9c1fbc32706460fdc1694d21a1da4ecca224b998fca211a582c6e50eba2b7463d84ad182a145c26084bb08aa287c6d28bc3171653f2353c0f929f605c46ce80f501de03b48788d33160a20045cc949921ce0ef47e483771e5a0b14353875f08ce021c7be46a793ee1a9a5ccd0f10ff21fcc0458c87025a257ca8246a78ca61a9c49385750b4a2e642a294811a412c1669980f929f605c40768aeb160a439c2ba874529de18fa699c0f902e2367487880ed026a1ffc699880315ce24bca7383bd1f9227dc2904d339b3a34cc672938e9a6703d407794b7000e26bc652895f026a03e46ce9017010e489c884875d15ba31eca8481e1098234ca913cbc30c9e541c3ae8add15ae31ec6ad92270d0e5426151829d0982253412b84550a2d541e12c826305420a7421284bb143e1d7c22a8e96a96f01c480b4d33a96e0a82582c0f91b3a03d4077808b160a04b46434b0582e2022c878894b12a62bfc582875f15ba2b5c6708c5b288a211c3dd8d330fdd54163bc95038ebe2b5c62d8d81246a211a9bfc64320c64dfaa80c6e521e553fe09694fd80e234baa7dc0f902e2367466e54f9826a04cc41954f780e2060aa7ac7cd06a54a8e3e083529b3b03e407a80ef01da1c7c38d87211b3a1fc4986910102661e0c95194f7011653d40c18281132a266463489fb071e0c8c193841b09960fdc16989e71b4953de2a1860125361724316906516ba249c2d252a38e3e1c8488092a32517150c30085c925154a8e0b8930d0fe21c6c4228b17162a338462591e125454a660c189991c2227ec58a8323064e211c1fb878905a5367607680f926a61c8438d871f02e203d40778d9d00e6001c4af8a6722121d8456b8c5b29ee15cc3cf88449b3b03b407c935301ea03bc94c8d9c85031e9c0298280a5331c8438d871502e253e436f92990ec232242cc8ad715aa2e2c32f8c5b1cfe2cac6bb54f990962e2c0c189991aa239fc2cc884b154a297c6528b2d0a7e159c3c584209b3b03b407c80f526a61c6c38a8d9d0dbe4a642cb4d9d90962e2c6ce52999aa24a621fcc3f90a2d53de0b8876115ae2b5462d8d811cfe163c2cb8073108e252c003878714b62c948748d76a9eb022ca2294f3933253c66a88596a6a71c7c387936f0b92171ca7893529733191c2d28167173153c638f870f26de171c2e4872102e253c45758b40a9e31c7c9b8c5790aea15dc2c2800f0caa1e0471682e326e14dbe31f85790aea1804301854526de003aa77c5c90b8e4d4aa76c3cd1d3953ae0f0829aa9cf13bc27694d79006532e38f90f0a98713b4a60c3bd13f152fe137826b046208b4117884b0352069c6d28e6509a20e3aa57c84510060ef2a1dc7ff0e5e189aa11c3d121194ee633080231a3d4e2e135829b04ca1ba470280011a3d4cf63a18768978f15845e3509f8226427a62bc08d08ce083c62b875ea6631a043ce8daca64701b42cb90d8a61b1c8438f8832a427508c160514785523a2413e48f596722d5447a88988b9b191432385cd27153d7e18d8065067d3bae9038d31856e06f46db4b9381ba3be25b9c06d17c5259e32383b5240d21be00685791ebd0ed62d386690b450846056943a81bb07048a381c119e200a40b880dd277224f48428817246e1b841088b731fd6406407c89668423070467880dd127a48dc9dc85d50052487c5ae929f076a057c5c982bb057e07a41088217142e195443782e1082d2e4e07280d906e50ed65c985a681bb070467884c7076a4c8c52a8c4b1a62070442683b501ba01b42ea86af1dd503761da81c10052484c357929f01ba3f7a94fc00f1de3249c2bc85a681bb0704909884d098e0ed49918a531906175494f80ed01ba035c0bd813317463bc4682529f8d5e175477885a10f2e151c1b6865501d2))) (q (q (ReplayFast.packedGroup 6 0x119c736950eaa2342d4861c5751b22430a958c3f7161630e468d8b0d186a03e40b881b90d4e03d407780ed00da022c0bc807117064ac4860872f0c4a383489287e5232943062d385751b224302958c1710fe21ffc81e43f781f205c4a8683f700e2021c958550d8fbe1fcc41f43f781f205c468480f501de0fdc4a9895f1786329453f85c12562119c736950d0ef21fe443d883f2a2242b444d884b118e216c39393af287a2d7c486551196662cf49d780ab2a1f0ecc425550d81f22e640b8550b93f639fc1938a5711354ac607c80ef01ea05c495886a71a1203b4a8587e5107e1fc440094f1124e40f2a85c0f901de03d40b8895f0ef254263fc884487ef03e407780f50d4e03b41fb55078a8a029c2d255018b824ebaa7ecaa5287953ee16989eb0ef153d612f8204a9e3058485050c1a13a1daa1fbc12d007e05c49588d09173221140c187f10ff220044cb89990ef22f2c850903d188227ec4f58a8314c2058469a83f70b8214ec49386cd009e4ebc860846729cf0ecc55252b182e2022c5cc88450ff21fcc3bc89eb12be04b469b92991332014ca78511d8ffe435677f8ce89ee705c43f887f90fe619143238bcb0b8e16047b94d9d877a0d541b6444f94ca39944f283f683b31f7c6b541b98d4e03e407a80ed04c6095c12e844f0372435495883bd03b213b449a89f883b34ac401d84a7095e05c40e6806f025a119c0ec8205195636944df89b913ca316c4fe8ce5223a0a6c14e8905107d26966f5889a807726946ce803aa5630734037949b133231042338204a1ab113c07680f901ea1a9c131825703720734037812d007e09741e690d5030626544cc8ce518820a6c10284b709ae111c95850d5879a493a83ec1831ad3385c42341b9807e06e41e6924f079a11d429389350a3e05c46b4907d00e6435283ec6af0aae089c21d850711e712541b941b9825a05c403881b920b2424440182eb288a26544cc8c6913f60e3c25b8523088e0c9a0dcc071025a00fc0b8893b126a129c25781d9195636944f288f3068a41f44ef81b91ad20bac1c5896f141e2c5c4fd911d107d06e61de835706aa003c4fb851f096e3d7414d81b903962df46db507d80e205c46418c5b13fa34dc357911d107e20041ab8d0720f944763f287df07ee0bcc66c48f382e224d449d8071223a277c47989fd0fca0dcc1fb82eb077944760968071223a05c414d804f25311ea643d87a8a23b24d426b8f4891e705c44ed89df13ba30d462d8e7f107e1fcc3fc8cd910ae2364479889883b30764177845109aa21fc21784d193c20a6a227c2570d4e03e407a80ef01da254c5e18a03089e00ec2538b09223a13447a454b7877a11d416a8f6b9eba147a268c03b026613446b494b7142631a45088e1113c22c2c5b1829b228a10b438794791a6e3dac6b988cd121224d2a5bc4d127660e34174842908560d4c1e6847505361f2c29389e1126a2d94484511d81de03d45e180ed01f21a9c227803b1612129c4a98a0304ae073c88e813309a20a6c4ef8a1127660ba4a3cc3cd06e54ece1c3838f0f8e0d4a9abc13310063c34a7a838ca23b03b42278f49877a0dca227c0ed01f21a9c07780f517863d244af825d04ae36742278b089ed720fc0b84f51913636163c682d2889f36740b88f511ed6113c6c283bd1a0e0d541bb83f1058a0b54170845101161e04194879b13f62c3c5cc8845108e1eec3bc4d85868a04cc2688d6919ea022c1e68e9d1b0935a60b88801100624d482c444f8112073c227813309a235a4a22444f81120ef41aa837707e20b1422782d49ed7111c7b58089039e08144df8c83288a0ef41aa837708160fc27b5c47513ee022c1aa9445247a416a7a8cf51068a3dac1f88355092a04cc268911d06ee0f3417483871426278414d91450396073c38786af124e35cc28e8226a23b13441a282c506ca147c223911d08ea0ba41c390f7064144762688171039e0a6c4ef89dd142231041c682050fe2200c036903c9ed70fb4a768f6b077a0ddc16282df0822102c007911d26ae021c227c44f040a26fc4fe8328a6af026c3578228a23b073c357911ca56324d4290511d8396073c04d82249ed70d14099836309a20ba43ed83870c0618045098d910de215144f086a3001e0a6c0e581cf013644e27a8c34501c20d5c074835b026613441f894ed05d20e1c5098e1113c20a843878d371ae6180c49a8d910e5e214a6cec6f7127623bc475849d07e2104c1bb8d9d07793d2620c8b090dee24ec4d28f2991d600ec6cecf6b1ea100ee49d86f711de0dcc1ba803b07992c2625384af143d26961de86f712760ddc4778a4b00770c7401d8e2c8d4f03d407780f901da1a9c4d28b0907763f249278e9d06e60fc401f841917862ecc56f8f289767128c2548a1e9613269412b82631b3a2c245d98de0934b36744d28133161213142898a4d14aa339462582a104b21d72584c13301f205c458486a71b3a03b41e68373068a424c40084d7071a284c4f08c4b26ae0a824d2c0f90d4e03b41dd92b1223a4ac43f88b091b3a03e40b880f501de269409a812d29f218244a584c90f062bfc2898a4d14a630e462d890d10861ef43f749a59e9213242898a5513c2312c4d2935784b243aa7a4d2b10d4e0eec0768fc91d3a0fc466f882f05b2466c7a452b181da1a9c07c83bb1d3a3ca49588c7d17f5) (ReplayFast.packedGroup 6 0x2c4c49a82fb115208c439388fd0f8606e407a80ef06a207340e7895314fe134415084cf287a199442d89d516ae2372268c8a904621c9c0b881351a2e0a4c5af890d0fe61fe42e08bcb153e2d3493b43518d4e2c4c49a81b9053e0a74267943d02f228b40ce8e6a85f723f43e186a7162624d41fb80ed01f200ec02a81b902e203d40778893154a212c5c58ca500de318417d8b5913ae02ac1348205045e28b217dc84b194a2a9450389e911264b6c1a884d1145a08144e082fb09aa50f46f78deb0fca0b444bb4c6184a60674a1e829a945b114c22f8a1e85f702ac4e092db145a37bc47088df10fe114c217885705f6340a516c7e517961fe486448fd8f861a9c589893501f205c4076803b00aa06e407a80ef0db2096412f8893154a212c4f48b8b194a3ca414e806f09aa23f4267943d1bd6117c10289bb186a25e446d87e505a11f0e3538b13126a03e40b880ed00760fdc0dc80f501de276c4ee8c35188228b468b87c30e4e318268bcc3502e204d40968b8b25e2212c36c92da8f8703e407780f5037203b4353803b145a277462089db186a2c4c49a817107ee01543e18c619126212c6308ca525b601bc12f8206945b277462089db186a2ed44f181710dd621640cf918d145a09a43f2853b040e073c706453b811201bc68b853a9c1b081c8c181cd129931864ee8c4111262a944258a07194a0d4403784d11c1a287c22f8c609c1b27746208dc988a640b23e1c9e116ca277c64189db186a24d40b8803b244e0f3432688a90db24ebc96d92771d3a3d746e48df309aa1f0a6e4c1710fe21ffc1d8818301123efa3e1cdf3120e3834267887b00de07343e14b1381f203b4353803b00aa0fdc3a64963839a0a8a43ac7e512c51f0e3bc8bcb1a4e2a9422f819d046239aa268c4cf045e134451247b390b23cfc87446658512073444986d91c1d0fde07680f90d4e00ec02a817101ea03bc3e184f707ee200426b81330e5e44746b89425008a2c5c585895313c625bc68d8a0321c24d5a1fbc0ed01f21a9c01d8055079a3a740b880ef01ea06e43e184f71002135c1fb813320b242ec84e86cd1b221bc433e86a30aea21d45a08edb0f661f943ef8dc910b2067c58985290cca28c45068b5724760be61c6838f06a6280c56182f912a537260b887df0fca200426b90c912de37241c7804f11264bc43938b5f1be5432659e8b671be61c9c5528df113d2242416888c711564324229889a9b93135c4f1896f05460a6c1c68727045e37223d9c6a701f203b401d805501de03d40dc83f72176364433e86cd0f8641640b884f71002135c099883f161a1ecc61a806f231a4b6c978527b8e5a074448792af05453fe65b18c5b10853ca636c82590dd6224c14d47c38f8603e40b886a701da03bc07a803b00aa0fdc7948d711f7f42ec84e8d910ece15d42d085a70bea331c07088529e5303e435380ed00760154a3c4b139b4e18042e387808f8703e40b886a7126a200426b813301da00ec02a83cd162e25bc93d47b3962e278c0558b0d186a46348ca889305361ecc129845304091ece58b89e3161a30d414d82a304b21cb46f743f7826605c41e683f7126a135c4009425108a0b9c58b8ce1288a01b40448fbe87ef04cc01d83f720b202240c189991c22354458a87b2816b0b5c01f80b48f6702240b8911f108a211c2cb85290fe220043f2855d0c0243b454485c9178600fc0b543f782e2200c1e6904728f20d141fb445d8fbe210a1fbc1330112060c67a8999096e132c6208521088e40b201dc6f712763ca401d405581f205c40dc86a701ea03bc1fb845d0f86015458987b29d830734630c19d04092c4e043884529362e643fe899913f6113a3d9c1710f86119c04383bd09da1ecc4cc89fb064e0b9c589884517321fc43fd87791ff238544af8357007e05b2589c08708ce0c9c1738c608f6713b41de893519d21cfc4198d991626318422087b3063131861de84ed106624d4630405588ce021c49a8b1719c22804674832705ce01541de84ed106631866028ff91932341c460405588ce021c58b80ab076633846748a01064e0a041948b0d186a2c54736813300aa0bb47328c612156215c36c88e08f8724d40b89059212204d440187c31089117635383f7126a03e40b887df08ba119c82c9091026a36a43e1cb1719c234dc52e445d81f205c43ef845d1a162d5222ec0f902e21f7c0dc845d0db222b446f445d837203e40b887df08ba216c46d87c3107e2c3c73f8b2688bb03e40b887df0eea1a9c1fb80f508ba19f46c88ec1107e2c5c0558a01256244ba760c93502e21fc43fa87f70e7e416427680871b320ecc43c89c11676228222ec1b901f205c43ef918d0eea1a9c1fb893501ea03bc552884b13d232941698071065227fc4fd8e1113822c3c674883f20b23df40e694f487ef03e40b881b901ea03bc1fb8b0d162e2c2c61a89e3140230e422e87750fbe229c3f9918d232a236c42d8fab10fa225c42594b31d813eae48389090e5a53f2760c32706520b4c4f28ec1129631cc267812d009e3eaa958c08708ce543c19489e705a511761fb8b0f1cfe2c5c6708b0d161603e40dc80f501de4ac422e52f192a6257c53f95010ca111766748183288a04b45c589531786280c53f83510b824bc4228845d129a287ca1e88ab1445378ea8889270b9253c46f18608aa1f)) (q (ReplayFast.packedGroup 6 0x154076827f1a9a1044562803711de23b424f86a7049e0fc41b980df0a0a07d40e3865503de0cac172877d118624bc489891708c60f841dc82e7064227fc4fd8c4b161e211c2f3876083eb127c127800d08220fc401b8653036e07d419582e5010e1df480b88c315d50cae1e683350656251c45f89170889141624f824f001a10441f88037127624b4461877d0efe0b9419a83bb066e0cac28288770ca606dc0fa888f088921de0e3865516fa21da57fc0ed06ea2bfc589c49b0d4d2bfe02a897695eb2a643134a3588ca022473441f980aa03b43818a3503f23c5c1ba41f98e062bd40fc88ec95eb1c0c83a4ac58f2a2e6a51ac0550e0603b451a824f01ce180a43bc1ef044d104e2098876946b0154381897781da09fa47ec77d23a121d6073824e8d4f039412741f98f2a2e6c6a641eb8ac6158491f41b98ffe07e202ac0ed01f203bc07a86a700aa07ac4bb8a5318b605c411280ed01f21a9c0b8805501de03d40dc81eb0d5e25dc5298c5b10ea01b48608a4d1a3605e49b3855d2876294473f89fb02e21abc9b3806d218235c442388450f761fec60b88fd077628cc01f800f12b20d5c6c8836d0e761a6c34e82d525de2fec6cc4a33929625ec04848fd88c601c4003895f13de1de43c2878911360c84215830090eb03e402a80ed01de03d435381eb12ee294c6418ce9037223f45ac8a4d18d2293c357887514660024006929e9467254c501909d0d5e05c451986cd0dee3644256867d0aea541c00785c90c82180431f812502c2150c3f884c522020e3496d92f106a6216491d487581f205c402a80ed01de03d435381eb12ee294c6418ce90372427447e8b59149a31a467286af007e04b451986cd0dee3644256867d0aea541c00785c90c82180431f81610a861fc4262838f05ea440402792db10ea0a6c11782f8946742f469a903c92ef06e42e08ca5007e25dc28b8515095a132437b892d224125de35784630aae25dc60a84c514630eec92748bb91761f7250ec2d90f0125de37b89598b52180c2a2800f01ce03a40718bae91fb1abc6708c7b19d223f42318557218123f628b8515095a132437b892d15e907ae02a80f501de11940f58b17015631ec2e08517194a097403787c3839a08120f5c05501f21a9c07680ef01ea06e40b881eb00da01bc4af87c311161fd43ff87fb14ba24b45cc8778911721140b847c382e240f4112c7f1108907ae02a846501da03e407780f50d4e06e40f58ce118f633a428b84ad044907ae02a80ed01f203bc07a86a703d51e3e4a4876a8ad712ec2608da4844b427437b90e70d461daa0f5cb3d03d507e63978f0c83d711940dc8171108e21143dd81eb03f21e1445141f9979633645e185c1025a322a0f5c7f102e21fe43fe87fb14ba40f485094f1125a049466384ad12b2060a0dcc1710372119404481eb14f62c5c59e911f0b2e211442388a30f0e1e7c3dd917c837305c40fc86f7037207ac53d8b17108a211c3f8856b0f76089401f812d0306266464189fb14a617044f98a6b158a1fbc3c387890b2615742b1856520c634d49fd8665801e0b5c1a845c1a45e287491542258f76252c57f92350fdd07ae6708c7b030604b45c58bc303d506e60fc8073178632940dc8b1718f607ae915922f176506e6045806d0dee05c4422856b07760d4474e8fc903720b5c1f88d0908da38b43018e1f0b921aac33b800f03d608922b5c6f702e235c4400853b8e7e13464968ec886a30eec74e8fc907e2337c236833a83f305c41a884ad0a760eec0fc84d106ed14ee2318e310116294452989fb1906316c1938d371732211442387a1025a0762268c4ad058a06e42318e3101163c620dccb7d037107e625684c9030e294c62d8845108e54343fc87e517962f0c0968073191906e61dd82d705aa0b645fd882f07ee003c1ab81b90762387c66f832d065e194c33b81f904490fde5fd882f1a760eec9648d0706aa1e041f8888b08da446a0dcc2d517f60b644178d3b05ae06e407181c90de217fa1a8c4ad0266131460a8c8d14a601cc62d8bc305f7211442387e521d906e616a82d917f60eec417835707620cb4197822880ab1a9c07c80ed007601541fb9227037211d41e694b706da496c19d42598db21bac55241b98d4e2c4c49a80f901da00ec02a80f501de0bec33e887d0e5a07446c881b9178604b4037835113ba0a8c14e84d504a638344dc825914650d4633e8d91146a09662b58565217506e617d86a7162624d4396887d01f203b401d81b913ba278473f8b651142117c516943d1ce106e617d81d10d4e2c4c49a872d01f203b401d81b904b2097c14e829f02f2133ca1e8a2d10b639a20dcc2fb03a21a9c58989350e5a193c07c817101da00ec0dc835104a608bc51682091376270461a8b3b25b6464217dc6a7162624d407c817101da00ec1fb8055037203d407782fb0c9a1bac42c819f09a227a42e081cd039e14ec96d88dd11c222ac3f28a2d143e0b444bc8b33232114ee0cf8b5916ae275c0558a3104d208bc4a68e0d145a10243c7853a8b83067c37585c100de19945ac89d701565144104466590b205c446e88e111561f94516853b257a08222e0c19f0dd6081c4dd8bb504d208bc5168e6c89a30f345e1803f249d0bee3e186a7162624d407a80ef05f61c9c11884d1178604b40e6829c89a303b407c86a70076) (ReplayFast.packedGroup 6 0x1cb4823923b051610a41338387277217ac069888ea47705c46a88cd309ae2bac14d8171045a372c5038d651c860bd49d9504782e21bb4794c93717cd372e5418aa50dd214ac2f985eb0f7e1712669c4d715d6287c6d28a83136a27cc5028cd30e5a2a94374852b0be617ac3df85c5000a08b4a754cd389ae0a84151822d2766013c6a482fe997304cc26b837d03de25540c1899519ca2bac3978811249e0a8265bc4d703de0df459481330306320c5298be7127a116428a4ab3927a0f6c82342398472286e8158aa4847308e435e86c7178614bc2f5437d8266334c1be800119722034403925b03de255409981831906294c26b8dcb02e2060c6418a5319c224dc49e85150a2648bc22c84a51a4e36943bc944d13ce14b442b82cd15650df60f781330306320c529899518d2339426b837d070e286c65b80bd019e1c843968be705363ca449e4cb786fa286c09984d703de060c4ca8c69070e32e4403925b1906294c91d87211b9624f465b84810a2548ee50d813309ae07bc0c1899518d20e1c65c880724b6320c5298ce50542321c2468cb71b97403ca72947a996f24f428a84591b95286e92d81ef0266060c6418a5310fe286c65b8c87201e493449e4cb78e42493491d437d997220340f7817112aa04cc0c189991aa2265467284d706fa495c1f3842924f221dc07b8cb6a4af52248e1437d86fa203440381ef02e225540998183133235444ca8ce509ae03c492b9279253e0bfc39689ef05462abc343852d0b1d49e60f781330306265467284d70852107415187211bd248ea92bc5b5047225d265cc1ef02e2255409981831906294c4cc8d51132a30e46348ce509ae33d41c78cb9000a02f406787210e5a2f9c14d893d08523ca679494e524ad32e693c872d0e4e4abc14d902b19714abe0278bf524ee10a494fc2ff13de40ac514527985420a8c2469279138e08fc93dc6c9121949e6027842913e2254c17f852f24ef1e9c2c9525b83de05c44aa81330306265468d8c6919ca135c39788111cbe3c3431382a119ea0e3c2d885ad0ac61584246842925f5493e0b8805502fa265468d86270abe158c1168bf528a546f65fb917d802a28ca7b6c07b204925564aa8055026606046418a5303de2ca47b6872f01ba2f9c91d8187126d45d632f88989edb07bc4aa8b291eda24f4864c3d519e13db6099895500aa06044ca8ce521c2135c1518aeb1906294c61c8c69165207bc0c38c970a2a24dc254841f2702349c1c6890d16961f2c4594b2980aa07bc0b881330e42523a4aacb2912aa07bca064c6b81da0f444cd83730eba0d146354b2992aa2ca40f7822309ae04cc8be8557292a0f4442691bd0baa168c3cb8d4a965307bc11181710e42135c0998811249e3db4786862701ee03c42ee8b2923e2011c519495583de45d491d90c910221cbc0b884d70266493c78686270b6216b42ae925129ca29345298ce51872320c4aa8be903052556408872f03de135c099893712aa358c03d91a91c25493e408872f03de05c426b81331536356c67089e312de31ec5b1818303020a8c1c7922f229203dc0788043238548ee49e947aa2eb4324408872f03de05c426b917500da2e0c91d893d0ede1d4c91fc6950b4d45d6099944519ea265405e8ce518d2346c15082a302860e3c7868627091a0bb42d6868722e948ee408872f03de05c426b81331546118ca098a4d1ac633946348d1b187201c403e82a105460e3478690c1019e1f342d6948ca19307bc06e90c8a3a3169c00691d0a19307bc86484d7026648d4a728a4d14a631a4641923b1292169c036817b01da0f4450a884d05b21fc493c836ca47707bc2ba92fd03de46f62bc857707a221348de831aa46b1abc2ab92510af247462ba8c8ea2fb53945268a5318d2320c0c183d1109a1fc42ea838f05b20b9c8cd511597ce070467850c9927a4152861c227045206dc0d9865503da003a860c87d0e5a243a67dc87f083a22820f7c80109ae04cc0f78cfaa17b0e346348b0b1ae142d649d9054991f41e464750a1836e08a2630c6f9217521de14d8c61054507be0f78c6916163832215ce71216907be21588770a0a07bc09984d710020e3c85e8e1113c242840c050bd962a3832850c0ed00aa1be468c827f009e08ac14d507594a6316c7065061942638440c04fbf80da445217bca2d17960bdc3d29061143d39c62bc8e232185123e37b893b11dd10ae09980c5100239420f7c8010266394443b85051002135c099805501e239c40f78843162e2c2c67089e312de30e4a22838f008a2f0c4a98007140e271c4d7838d08560f9c247848d1212243414d868103c110ae1a987cb12122434340842b0e4e078411f829a9e53144c28a922f09020fd450f41ef80aa1fa437d81ee9ce3200426b813319f639c478cd4e51e2f294c76dcc5b108933ee67d838c9ce30d1407688011dfe526ca3c4e6b8f4a228270fcd490b2e2abc53385729c1f0e3c1c6895f05f2013c246829a9c1b20044224dc18ca61d4a68bc8431c2e05fa645c843151e17ca630c727047d2ebe6e082fe95ff3e743b54aeb84621c9c150491790fa49ea489c41d0852081245fc1a70dd2099a447c7cd06a644a42e2487790023bfc353c1330302004ca2240bd818a033c05e81808a0b200419ac72121e10cae4878c39161507d642387e721d907be57f82c503f2)))) (q (q (q (ReplayFast.packedGroup 6 0x278c670812d0306010c151524f80fa2f0a91dcc7b29c9253e111894e8d731ae43638266a3a3241c43d887d0ae116f665285bd19b14186096806f02f93dae16a82d91eba3daa827c181030a01ec5c550478112365a808c3c321253f0e7ca8f709ed7182469d4f0d8ef2397e43f8d269b9700240068122935308b42e141af935206ba05ecdcb026602f472f4eb1a1da2112753c6d128dd397e0c08c8315ae13dc49a892f079a11d428f84e917523fec09094ec9b97397c23a83c30a3e11d41e184e51b963d7272fc475111e36e41ab83c31d623d7270bd4891785384e111893c9b9740246e54dfb80da365a6e5c343082248926cbcd690309344e1e1851e99eb41a47b54ceb8df24be2669c3bd08ea52dc28f8f5d16fe521c6dc4cb7877a32da65cc3bd0df2048465bc27f20d23d7428f89f709360dca5d7cd6902fd2bd649a90310ee12ace0038bc314ce2f2c2b8885710fa226250dc0f700fa05fa505c7ff0e5e21ec2b4890f096e1354267888f088e26924d8c6af136225547788c8e93631abc8e849558aea169a4a7c93d0eb1223e1de851e90ef384458a8d08901b1bd432a46bd9c2e210a246c8530ca911562f685ef0cb214f211bcc93154506ae09984d703de255405e808b19d608dc0d5423983c226c44e342378c3224f20d5c1ab12aa02f404581ef02e204cc0c18c8314a626646a8899518d233944cb8bd5176a33ac26b8237201e0154575828b140e115411c800519ae0bac1be93b307ca1204246938a88ab403c26b872d054643840ee84548473135c0b8900f0516281c575823906fa1af41178455943e203486484550a1920362548b0920b91af614d81e11c0a26bc45f800686fb0f9c17493b28473135c1458aeb045a0a6c8158e050472350a145caeb0516286c39682a1054608b43438dfa85172bac0028dcb0e5a413a11bc955017a022c0f781710266060c4cc8d51046e1cb43938a1b06fa08dc393872d03de255405e808b02e204cc0c189991aa2265463484d705160e3c175845b97ea16621bec2370e4e1cb44aa80bd011607bc0b88133030626646a889fb132a31a426b8a1b051633d41c78beb06960bb45e5845b1a86287a145c1ef12aa02f404581710266060c4cc8d510473201c4068e09179508de0d58955017a022c0f781710266060c4cc8d5113f62654672899717aa135c15082a3039e07340e8828b100e203435e837d01e208dc11c8a1f1796116e22d82c906511af60e881cd1aa2022c07b852f04722f2c1658c0b129d0df65e1895f179629bca3a428b89ae04cc4aa80bd011607bc0b88183132a339415181d1039a073c15081ab13323544620899717aa33d465c848d05160df435e8877047217bc50392a290ef022c07b82532822116c107437d85420a2c24682a303a2073450d8bf5140e0d4c3e085ed00aa03dc709428b891a1b1c44741ab92aa02f404581ef02e204cc0c189951a3631a4672899909ae1cbc4088e5f02863c3431382a119ea32e46a185ad0b5e157c2468bf506a6280c4d88a2b07d2254c0f081a1058e03dc4a740bd817a07bc1118c7d017a06ac2419011141506ae05e872103de088c4aa828b00e601fc0b884d7026639f456e8ce113c631ec0c082a30a2a03c422c8d12817b0df44aa828b00e6022403f81ef02e2135c0998cb7156602f439687270e5e403c49b84a50956334c0d5818101e2329468989c910ed06ae4cb8c8314a6493450f8605154a06ac29586e715c502f60f789550516022465b8ab306fa01cc03f817109ae04cc57a900f126e12942558cd30546344c05e80f1197206044068995190631a45298387249a2eba689cbc3140e287c214924d1a264eca669c9df19ca320c5268181249a365a57ac95500e601fc0f7817109ae04cc4088cb917862bd450389df1ab62844786838d0b5e12041a94cb9826602f40789061071932de1be89550516022426b8133196e403c3978811197206044ca8ce518d20a8457a80cf071932e6408872f06fa25541458073011201fc0f7817109ae04cc0788af513be33946418d5b142229347e18627071e14342b0841d23852bd64aa807300fe32944e489b310221cbc04481ef02e2135c0998e5f05422bd411f864f0b5a078478684291d4e2a6a57ac3e7091a07841c6855f15ea284a65bc95500e6022403f81ef02e2135c0998937127a325c28980f1149e29346528c3519ca31a461c8cb70e5a1c9c42586e710b202c447088dd0fc623e445582f8996f32944e489b31786281c26b82a1054625a49d9823f0852193c0f0496987ce0f9492a437d83de2ca44aa828b026601540c080891906294c55981871e510a2e0f7817112aa135c099837d00aa2ca40c18997132a26645da8ce518d23544575828b07ce0f9411790e105361cb44b4938b09462aca4b4c171039a286c2cc852d17ea2fac403931c8acf1ba40cf8266851704cc26b837d03de05c44aa8183132a339457589991aa231a44cb8bd500aa32dc65c8cd3208e1cb4145829b039e0bd650d8a1e85171cb40b884d7045a0a2c6e58a1f1aca14b472182f512d20e3c2b388071795411e15082a3045a073c0e88dcb143d334e0f7837d165232e465b813309ae05c44aa8183132a339457589991aa231a44cb8bd5176a0154669904705420a8c11681dd0852372c1c78387140e201c1a9504782e2354466984d715d6) (ReplayFast.packedGroup 6 0x18ee02b805d1a0918e61e2833e8c6f21142c7862f94f22c52089c1130c5e18e42bc863b0c6e041c301848d0c0134062a28543001e1e043ea80ea98871184a748c3d9886083a3adc0ab162d1bfe2338c3d107d18e631786ff21ea18e41da8f790cce407237fcc33200118e632a862f1a0a3e74a7892070e1e044c3f8867d0e8a1a342d093790a86041c30486ff1742169c05784670d9a1d6c56e8a010156169c057806d041e3e9c5688c390b4e02bc86c80bf00da407c31c46ff8c5e341437f8d010d9a1a342d380af00da3e74a78870f0eb62b740558467041d3406a7881130fe218bc682870f1f3a481c33e87450d1a16842d3806d015e43642a1860902e20de43cd86ff203e02fc31c86cd1f3a1c3c68046398d9a4d5426b8171121a2804233863918f20ca43c4802121dd407e366875b15ba2b540558e7f08ce228c331820e8dff18bc682868d26f21bfa779c3d306b60db231cc4d708ce20fc63c8b1716162c3c0558a01187239fc1078329121a228c01086630f1a43ba317c1130b8e18d42e4862d21b2168c5ef83b50a8a150c85f8654822753c480f81130c5e3bcc2e385c90c7243643238bdf076a3fca779c62f0226190c2bc86ff820e180a31cc579020e15dc2e38b8f0f0118be089901f29e23bcc31794eb0dfe1a349a3462f8226191c32285750b8e172432a90d90cce2f7a089d0f51866044c2a285a30c7218bc9b7501fa07a30cc04b90d921ea041c2e486430aea167480f4ef38226041c2fc90f51de5540606a89df053531e60e68c788c7b18f444354fd8aea1692a7acaa521d92cd659a890ea6bf4d7c6d254f1815a2d74a78854112aa1952a78c0ad0b5153ae2a085f50caa15d43214a2b8c0218b42d2448d8a8217d42464863a75a501411788b5168a28ac4318ac2a7372f2c66c8aa516564e6aa5cd4ef0c8552de5fe9225087e0ceaa59c3bf02b60642a47d1010c6a15443005437877e0454a318190a7131c84264938921e643ac65887f30ff22b74a1b8c7b24da54129c4c15b0d9a0efc08c860327120642a46c7210ffe1a92a3dc3c528eb30740c8546f879e0642a29c3cf032d49b693685152972128ca294f0988920ba428a8f090641514e2248d26a8a304fc1759424a85b343c6c35411824a063aa06c7e902320dca9fdc1450c494ee60db81b52496484a8a9c2e905da454a58fc867154a2c7a9b3cbd528594aa65da92a8a5fb1b3c2d685ee901316bc4048624a5f314ac5e352e38892143625f850c99ff1b8c67f52b1811a1454528895b1882354410686870b2d4a7e1ab810d06d941d6401855f0e2e189a5f8cb81108d256e0468a5114a6295462089fb1aa2316c625820d06520c9c2cb8845108e1d7c02787890f76185c70f46a59a1e1d7a198c089011601b4352833108ea1eaa198c6a5011201b419887aba14220dc5be86550452089c0dd81e7049609241f844978ce61c32198c6a50f562e8c044808b08da0fc41228b7d066205c4971876b050a19cc386893686630224352808b08da0fc45be8245093e125c223833104561eac5d1807300fe01b483a8bf112b636ac4948e55125a21e40cc84ad0a2e293c5288a53176a39fc62d82691136234442350758112022c352846d07e22df424f8497088e0cc43d58ba300e601fc092812905822f0c9588801070a43b46d58515125a294c3f28d0a8d4b0cc45d18089011601cc03f92fd0d4a4a7c223847526ce256c09282bf096e492c83a851492b70224045895b08e94a7e94f808900da4be41144bf1898e2fc29b3c3c1057612dc9258a17024a2fc64008845162e338463d81810a2649340778bf08d4b02245be806d01121a945d193b9257a084c97c46a597461a9297ecba3011201b497e93670d4b07a435293b985764e2e9bb9066a6cf4bf40448ba326af2df4a4b52fd81121eac97e8b7d25c54c764af944ca5c705c407c833117460224039807f00da395411486070ed60a140f481e5088e1b3449b94c912b6293c092812925c62f54323895f0b56161c2f7879b28994bf60b880f91746022404592f908ea084c10e83c105760a1425b8125264224da97dc0f903014be60448b7d00da022441b92f90ca91eae044806d0f5620dc5be865504524be63398db09f5b3eb40c052af8f5a161a850c83719c72df48508654962324ec58848498952338a41bc1e90d4a089a3d5c7f11746022c044806d088e11b423a83f11092049431d906712b64abc0cc821d036636c414286cd25f212b4603892d0d421eac41b52f98a2e293c5298bb518b609bc07c888aa55f2df472a495b888e2e8c0f4821b1b62525c6038d91095a03e44ad4849974602248eb821b04260cc4044808b08ea1fc45d1806d1caa4ac415f84f510924aba95ec80d04f9212623a82851282175440e884905b23d7a958c1e9088e2e8c1158245255e12b428b8a4f176a36c43668d9101f209aa957c44727ce24b449b8869898e2146422855398921452198cba30112022c0368169255e34948ec920d05820afc0f381e507e2214424d800f16fa19540dd8229088e11d419887f1104a18242a98845162e31ec6cd8c0710d219ea198cd7b06620ee2957c089011601b42399329011207a4045847300da4a7c951cb1b04514a7e0448b7ca3b3349416082bf03ce476293cc44d2501465e0c081850082465a92dc1b5036e34949039212a4af)) (q (ReplayFast.packedGroup 6 0x1b643758259203e2d245e590e1116a288e3f2919290c705c40ad90a7022604641cd8b8d095a04940ac90f51dc219645278bb5149a31a45298c5b21461ff44008cd114a227ec6208c350022288c11688630fca43b422780791785218e1168231045e12b447088df10c611849a64a2382b605c4853811907362e34256812502b243d47708659149e2ed45268c6914a6316c851880119ca30d415094051446238446f86630d82407a511cb8d02b205c41cd815b0cb2293c5da84ad04d63b84a028a4d19ca049415090a7023243d46348a5318b6428c4008cd1186a00443f290ed13122b3407f8731018a1b041c38a2311ba101c7fe50a382e23344008883f071a0e3c3f282ed1cca428c5e5822d018a19f412c826a99a31fdc22e4b8d8232437c314d0f507a645ca1cdc1190dee18a41cd893b1f3a33448524629a14e1bdc08c8113005e118c5d086031c5a17242c28629011a4d543238a891f3a2e8c2648aa30a9a2e329aad0a708c600bc0ac90f502b615445c69150a36f219c16989eb164146be0c780931a69461634182a0a2f71cfc70750e98cd623ba86bd37d0ebd429e08c83cf21ad40760ad83c503293ee646d8f1b8d7622d278cc1cd04193b860ac84c502b5383e49686f70ed933762e490a6959700bc0a786450c8e3b8400748318f6a0cfa0a7c02f029e46da399c171108e21143c287fd21da298453690e9170919a634088a085f348cc5e54189823251ba083c3d921ad00be17c8fdf05f218c408c810710621eb4416879b0fe20f3c3348733005e063ca4e81250c6a004470781190df23c6c2ff402f820e1eb417c8119079e19a40c48c230c823e74378802e8e6705645d18ca30c82308a334c2f90fe205c44228b1718f605c408388310c6245440ac87ad0232328c61186410e1e3372318c3d31fbd0be60b887f105f219a43188107105a1dfc19a8fb88c63045c3184669820e20b441887f102e2131c78c46318df200be083877b022638b430186350c62063c3b5802f0cd215622cacc4929c90e6e37b893b0ed90be68d781190736041c41688310f361fc40898171203a4a5c263917b261a12b45278a4d14a2294c5da8c3518d230e46208d5118b620fca8687e514ca2b0c5e58a5b159629b49aa85950a5238b43668d910cfa461481b853f21d219340cf88dd0e66501410388ab052a08b417c5037803e40da9aad3230ae619fc342890ea647014c026838ea2f705c437b8e2d08ca539470d852914a2294c0cf819d1882354473f8c5b041a165485688a3107e01442b9878522f5407608c839b020e20b4418879b0fe204940ac90f50c6a004480e8e0f9c1e1bdc3014e0f89ae05c498684ad149e29345298bb519ca31a462d838d107e54343f287791c1e180c11680c50d9a09aa80ec63521ea04641e9901d032d4c362638c14a35f046408387af022601b404683cf067e064416b90f48737041c416879b0fe2044c0b8884521e22c3c58a87130e32354462593cd0ec2212c5358b850a52046494d4107820e0e6c0ac8119031d0e6e083839b22bf04643d2c3d3032d0e6e08c81710736041c3f894b321e221143908b17220231ec8a883cf17210e6e083839b0dee04643d251599e2e144a867c66304dd371e11886bb04d50e6e6e381190736132408387f102e212b48678187149a294c6348c5b107e54343f294b3149e2ed40898171020e1fc41bc877d0b8e2e8430086cd0de236442ac867d00225044877c38f071a0bb47328cd9018a52fa867c10702e22f4c1e7837903221f548af90f48737041c1cd4dc7820e045c37c87a5831e18d43014659898a30521cdc119293a523c0c74107820e19645d1839a820f4564083809500ae1964049846702e2017401f806d0fe246bc6e387810f0643bc3d28379098a14545288a53188227ec62d883f00da083c0b891110fbe24b486747a58fe220cc2648515149a29445298c39188227ec62d890f121a3f5c193883f0f4a1ef496cc30112c21de294bc3d3032546be32c86311f3a1bc408c8602a2b31c3c8ac839b820e017402b8dc70cb201640b892d90582045c37c819307361db41bc891aa2b3041c02e80570e1e371c3c08095012601b4877878308ce05c43f8811903260efc2628515149a29445298c691882316c106820f107e0a541c687c113f64446193832905da100c01094faa1df041c02b90df87a646ba80fd1590e6119660b88107012a00fc006806d0fe2407c86f871b0e421c549869101108a1e0c58b8b0f162a28046a88c4b22224c8c3b086591096297c535853f0ae600941768322a1bf33740b850bf8792064a80fc17102261fc4083901f00ba016402b90bf0e1e43c40b850bf82e2371c16084ef06f213aa80fc093012a00fc006806d08c243c442292b1162e2c3c58a80ab1aa2312c106820f22224c8c3b08687052e109433086b71c0d041e08385c91846003c01785c718ce01b40b887810fe2211458b8b0f140239fc2339296820f041c03681710c06407c85f8c1d184602fc86f8d910dee1be45be8193214a0f4c256867d0fe2250423191011066246c3c1920d22a2293c5288a53176a27ec73f8c5b06520c9c7e8883f05d60bb43ef844f2156007472b50df822605c408386030d9a1fc44228b0f162a354462585970eae15743878d04a17f407c0898107203a02e47ec501f820e437a80ec02f0c01) (ReplayFast.packedGroup 6 0x4d3612281b71caa09e49a5c1e51e954cbe66f83f0a64f018c2c4531197ba3c4419f8357198d15961d0830506da03b42b28f4aa60312b49a54ee182763b827c0cf81126d47e61e691f8a5f300249974ee582be3b92978c729264d42e601690b8a397286ca5a510b925e442a67cd1cb19f141263299048a19b1b6486651bf87a246fa88ccc1722314b1626294128f671e2c3d95265a99224f27eac74924c90e5e1cb8fd4a5870d9c92e52af801a4c42943c847127944ae337912aa4db04d4a1d4ebf8d1e3afa6a7c0f91a9d22fe07d88be838307045ee52698e5250a292dc4d32601484637b934ea337021c8cd4f3188623cc2907c137250d455626491549ce701547394ef3820a3bca8f9c16924b545fe6de917e89e313c49345165926a45926e6c9351b99479641992c2a37720cc96251af879647ca893c3bd224d44f61e2913c9187127c4614795806e5202209c7950825464e24f824e98a712ac6295185848636344b551738fe2200c8b5c3571af543f61a2836ca1bf211c42287e9100600ba86bc70f21e62004401874aa14f0b046bd83af03ce3c12772d20d0e960afc0738ee5255e3412852c3bf2041428e0a8896a9ff33c146bd4f8586de0c744734f7d898e32c2773c3bf1d224082770c0f30b62189431185eb0e4a4be2743c4c91c6f1ffc42845538aa6211a614c8a5093e1264614890c99cf131428a4cdd8fbe3df44214c918ff621125c6c4c5028a0a8a583c7e9005d2c061eb819695f306f41144acb8fd231d24b8c2d507ed259628f8e87142d1fbe137826b01a22fda3a8c7a30d0a36b23a3c7e71c6d1ae60ad860907923852314c8011ff24ae22e0ce8911d1161e03a813f039a0bac4b24565833a09ba2a8cd271b4a194435c85b524210df604684670766387c193414f88c253a42b2895a805f046401741138d0a2262017c11302e20df4853802f029e00242a8815926da17042c38193031e0f240b886290e1e191c2ae85971aa22b543b086cd1a6918a686b90f10aba200477345c1813e328a2c3c4612562161c2e090d70ebe157456e92c50156280463d820f041a0c9ca7483ff0d0e013c6fa45c188c21c3c323855d0b2e29ec0558a0118f6083c106832729d20ffc341847f1bed161e23084c709721d2c323855d10c6165c53d80ab140231ec107820d064e53a41ff86831bed160687686dd15491546853858108c6053c2c0811306fa05c42c385c1013e1c6c314874714a2294c52a8e7f18b6312c42388450ec21eec36685511142228c533879d0f0a2aba3a3c515098a52ca314c5870e1e00bc1be814f0b02002c53d8d5118f62b5428a87611dc21b343238e2d174216122e0c37d0e361c3c0b890a7022600bc046846112b6145477082970c8e08342ae91e5137d161e089837d0b0205c48538bf121e21d7c3dd8add15ae02ac5008d810b0e023423088630b32083419387870d0e073470f458786fa16040a790a70ebe2b7463d809f22a252ca2c1cac316021fba2a8ce2d174214a42a891bb0f0116061e98629032515662338be11cda08341d988a1039a14fc3d190fc829f053c87a92968a9b2004878414f8b0243d4017814f001a153456586470efa160c2c285590b0e26b4716458797520df22acce2d0d9a25c44d6454d86fa1c3c3af814f001a05c41be8581214e43d4089802f15ba2b5c63d8c5b1b02211c42287bb0b0e171c57c8e2d0a52156432a854d0f021e6c2e0936d0b3117063a89151160e17022acc6530e8e1d142ac84c90ff21e0c936877895f3044c0b890a706fa2b5c62d88450e1e1b344b889ad0e8e1d142648801196211849c44971a14e0df456e8c7b095a402c6118ca30cb252ca2c3c6430c02180c34a93731359053e87a8113005e003c2e4814f0c861a542c3877b0c021564337860290c7023486b4581805e2be4a4e858121ea064c089817106fa429c611886312e21d1c9039073241d25c628283c908c2132495848638e1e1d148398d4d0332315a2c0d0f5005e053c007805d0c8d0df61be86f90b0243d408b916b1a9916061be86f9022e00bc0c78581029e191c6a6805d0056003a2c0c37d022e0e6e37c920f1f390df6017811906fa0e6c0c78cdd18450e6e017837d07362e342568113214e118404694e914a227ec73f88630de236447ce86450c8e171c2fa8581273121961df837690c7044c5c690a708c202340b8839b095a53a45288c41188a27ec193832914a6316c5268ce5149e2ed4431886512e21324a868c911cae2bac00e80c100964bc2648c39b02e22e3425690a729d2294c62d89712a1a11849b08a50988b067c1074971805e0df408c873f1512053c32285c71f0921961cd8b8d095a429ca748a511882044c046846106fa2e8c0a78c91139d218e1be839b171a12b408c90a710c62e8c9b6818f029e308c4e7846329d2072c6224863971a19f46c8837d073612b408c90a7022646bc2b2c461011a53a40e88c4486fb0e6c5c684ad02e2046408990a7024a056487a815b1dc219640088a4f149a294c5da8c3519ca31a462d8cd1214620043fe88630c9e15941be918519cd0df6117822d12be2f0c3bc87e506f9159603c82eb03b615944b8437d9692281c45a837d11b6219450f486382e2056c853811907362e34256812502b243d47708659149e2ed45268c6914a6316c85187fd100233446728c3510c6))) (q (q (ReplayFast.packedGroup 6 0x34b4761435b87da003c1ad84a106de0b943be88bc893b3964123817109c20c744fc89392926138418e851f1cb24efc38789f9048e24e40b886e1286611d42238f4b007e079469c896b024a0594696881102e21b8450d875728ae2b5c5688ad509a6356c61c8e7f164e50fa1b2c5ad0b622f02123c4e1063a27e428f8e59048e24fc76e8365277e24543a584a10caa0d540db81371ae209e413e8b1701da309c670817f00da4d321b2c4e1063a27e4123893f1cb21b9424e82bf09c20c7428f8e5913f211d4123893f0dca12741e08217273a04943828e232a3a0d94a1a470581f21fa4726449d922a435c8bb43658fe2138428f847507de0f049ce821b16a2200c0ae83550762003c18c87b5259d091e270831d0a3e11d472c9095061e20044228b1719c2091ca7d82bf078204940f49524848f396427083ef06ca25ac0f481e51d12417c123800e86cb138418e851f1cb24efc3878475061e42544008845162a312c5858c391a362c5c4b78ce108fa04941b284a1068a0e2c175849d1d7609fa24ec12501da3d2c090817f02ca286c04586270c4a20242d685b112a6001c5a28a67116647421b2c12509c20c7428f847513f20c3c84a8801108a2c5c6708e59093a238c1b9827d01da3d2c6de821d02fe018c04585a6863b396427083d5079a0ef41b2831d057e0f049ce81e90e0a22e44008845162e3384a938f4b1d124e32a93c1252a4b504c0c0942d81da03e487354139dfe34da382ce5906ca138418e83c1273a1c140f482bf024a0f5424e83bd079a504c40190670caa50b4a928d691a6d54960f4865520ce2d7405395058a9216a2a16c1bb0dca1fa4711854f06ea38b401686670452111ca918b50a82739641b284e1063a0f049ce8705057e04941ea88a5077a0f3423e94130fca1f7ca16949d962e2112a16cce112de060c0c0807100fa03bc73289530716280c1a954138dca210c5868b17186a338450088df11b2060c0c084af00e201f4077894b194a27946d282e908a2215c16983208e0b4bec7a582790e0a4e3297dc1e920e652722a6c7e928590c761ea83bd21ae153400592fb06ca12741de83cd07aa0fbc1f686cd048e504c37286e316ba04341ba9505063a147447742479e96091aa82d5050dc60434873454d877a0f542a686cd21ad547e7a58fc68a9b4bec2a68f4b2719153697d836509c239642a681e9077a0f341ea941321ae1b9437195159c46439aa09c70f09c2545c29184472a4643c437288011171153638783bd07aa25ac0b7854d0e954bee38783bd07aa396427081e512d605941b3c80321e10d961de83cd07aa396427084a106ce0d941ad94130a3a545497d827f04f206cc00781e5273a25ac613805721854bee72c84e12a3e435c15f83c1273a04940f4800f2a3a04944939525042a1d8401e92fb15b95496a478228aa3f396427090d7057e4e74092800f2a3e03e40c08e11162a211442388010fd224baa8fc1251c5a1514a8ec08b1911545672c84e10d9a09fc37286e3125e20044228b1719c2545415f83c1024a07a469b90e6aa2b24bc40094fb8e1e43c2a09ce5909c212841b394130d9a547c13f541389c23964250835b06ca0d9c1ea8523077a435c6d082bf07824e74a7d8845024a085c109800f28262c5c01e92fb99c24bec2a24e5989c20fb4122849f0492545472c951d0a3a0f541de951f21ae4f5c6d0c7f110023682a8ecb5d124e4f64a8282270caa06ec1254f3790024f5a72cc4e10a3e11d424d849f048a396436686e50dc60dcc1b788ed023e0c7272cc2450492126ca8a89271e6e2d74115876115a60dcc1b78bb50066099c1258e58a6c705c41b9936306dd5456122849b09c2545428f89f908ea022ca8e876115ba338479b8184aa47022c3b08ad71b02165c56a8e7f11421a1456e8a012032322419380ef01ea04dc140551d8dca425449c830f10023cdc896551589c2091424f9413093609241ea951d2a29504e291844708ea547c848808b0ec2322456e8ad71402316ca0983d4aa430e0c422551f8d9a1b944755515879a0ef41228249093e138428e95172a2a1b944978801108a44b48788b1701de03d438c8ce1221247844af551581161d846448add024a04dc67082c1241a0614125865501da03e4a8a551d87aa0ef4a8b89512a3736e4493824b2a3302dc02b82c0aa2f1c3c86b86e50a9a24baa8ac1710116153c0dd8011045200f4333866b05c617fc47685c70dca1d843c0901918ea2b743cd80ef0fca1f7c500844ea7b3249c9ec551387da2df4a87876aaa23015c0b755058ca65412a87cd910de254160f48f64a9f727dc12293be8d3320044228b0f1cfe2c5c6708b0d17aa111c09b817f01161a643f485ef0b5a16bc8c854f18d561bcc3b454eb92763e845be86f30ee151be477946f0a45255e4218957162d52fe49e94bf078253260518fa0a97f085c29154b5879a147a57cc65516fa2be2a4ec1e524e1523e339865492cb11d41e68964a90339fc451546f90da285aa14c8ef0cd61dc2832c76115ae316c56e8a01010e119c8329413908a0e0c1935411911a30aaa02c3c10582037c126539984fa3b448c953898412083c02181e2a6fb07a40f28e891d6e41b29bcc6cd22154dce395936d8e4a2a929aac3d71fd507060e083d09d2f12ac74b4c71826e115c712818307fe31c29a7c8111a89) (ReplayFast.packedGroup 6 0x25bc68d8d43042e03b407c837b0e1e18942d587630c050dee08f821308fa091c0dd821b127a14741538215077a200412581371a122c345ea8c35162e33845858d1b12de350c10b80f92a25085e0bf806d170601c4045807d106e0d2c6c88e930ed61c3c10b434b8dda1fa42f785b1194a2f0c6d28b09152d092e123821b03761474018821309c20fb45d193cb0582092424d87ab12a2092a153c1bb0436147427094b48437047c123821b174613842918475037608541099091026e0f546848b1719c20a9c69b92cc854f11d407c86ed0d31086e27085230062091c1bd82c0842b00c412384e10e8624d416082bf093e248a0ddc2471b9a13844fc84e1242e0a9c0f281e9042a091c49e811f0062084c27081bb17464f2c124849b04962df432a90a71002211458b8a010436022ca82421ba1720dba0ddc2a703d20854123893d023e00c410984e11a122c5c50081bb01f2364428f844704364cb4076808b1a5106ee6848b1719c207940f483ed03760afc124849b0f56092c32a90a7026e05fc0458549253906ee6848b0b1a362c5c6708b0d17aa1ffc3878fa116fa1d8c0dd817f042e022c2948e930dda1fa42f941bb9a122c3c73f8b0d17aa04dc09884f1001e06ec11484472902215433d85490a9e42b437687e917290a9e10a8247127a047c018821309c20fb4160896b0e1e3e845d18b7d0ec6092424d87ab1caa11d40dd86771a12003c58b8b0b19c2346c3ff837301da372c10b8137241e444c3e985fc842f189c0bf855d0116169210ac247127a047c018821309c201b410a82c112d61c3c5d187630492126c3ff8db90a3e34242238b17161633845008d1b064e0b9c1d781370c4a05fc2d580ed01f2180a10ac4e1042e147a08fc3d302e500c61098247042a092424d82af054e2df408f815118460d2c78e8e550f2a00c43b7851d06d90e26366876a823f0e242708213042a092415782a7048e2df424b851d127a24d49f5893b093604941ef84a11caa00dc89c86f10ed500de08f803706d912861578dbd2a3600b41b644979e3a546c11343df8fd203e45be8843162e33840bf806d1caa125c3b54389842a091c5be82af0edd0ad66c8876a842b049412384e1042a3e843a18ba316fa0ad41a583890a4611d41ef8e5500da12840bf8877297d128602b8213048e03e484892cd1afa05ba1efc247042a3e845be83890ce61dc21c4c247042a2e8c7d08b7d056a0d2c3a1870f0426138449e893b0ec64fac1c481bb0cee0f7c00780d701c603842ff84a10dda03e43f48f0b114a22f45868b0b0f722f5461a8c390bde236448385ad1cdd0f7e092805700c6058c11385a508ea022c6b88b171616338468d817f0c4a03b407c85ab0bfd0e2672a8db700da015c6de844708ea14746848b1714020e24194434b8296054461181bb1ca9085610a834a87130b141b68d9d01c205ba1a5c2470ed6091c5be4215842a13841e081e90426091c6c883df01f216f41c48d91180e049449e893506961fa49f5806d1a2d16f612384e1078207a46c88213042a0f7c07c8c070d9a049428f89f908ea24f449a87e927d621145868b1717aa33842f9817f0a52022c94e43df848e13840a58c2302e60d2c1c4c52306f7086c3b7434b8a3a1d9c114421589c20f040f4948f048e13841e082150ed5084e12384e1048a09b45b482bf03d2203495e827f042608548bf426d9f421cf40db92bc848f1384123826d048a043c85181e526fa3adca4992fa821f043c7e3426d848e138423e826d02e20f7c37191e70a3e27e4223847512660d2c38e875715a62b4456a8c35270e2f5473f8fd124ea42b44518b2710f621fc6d78d031a4e37ac54f944d1dd2095c97e434b89c2091c13683df0a3e29dc726824902b2408a136c24707a60d2c72884e1048e11f484a851f1002111c23a8845161a2c5c5858b0f162a2ed4500896f1a3630e46a88e7f189609b445188a110aa21fc1bd83270642005c26d8405284a287c065804117850dee1a284e11ca2091c84a880106f630a42508d9318460e240ac802f0dc61d5c3878afd05810e2684a871d0eae1b34476426d84da0e2419084d309b7228c450840510fa240c69391090ead09b617582ed05d209b450f8d2714da228443e91090eae1c74919802f042214ac5c2426d89b6228c2008407080a0ca4036819101da04447f3811903ca1b8c851822b04d9136e092815102b2004438e86270c4a1d5c45188a10da61b7c42f86850b7a212a1a5ce5109c2091c23e8e59024a05440ac880307a6147c4fc844708ea24fc86f8b17161e25bc73f834b071a0e2c21184db14822c9c50c434ba1be2c3c73f8b1714022c3461a80110dca0d14a06811106da0b1419082eb05d23aec2578b0917860d2c82fcbe11ff93aee47088df10b6215c3e58ffc9cb3091c1e98e5109c2091c28f90df162a312c72c83730dca3f9c0f293c70581396624d896b1c9a07947f381909ca31384123815707920c3c28f89f908ea24fc1aa84e107de420c1d789191e0a07941604e4d813e085c8514d39826e200c7284b519896261a24ec2791b7a2ff21adc2e910fe134c8a1431d97aa30d42f988d910ae14f2123ce5909c20c7428f89f9088e11d41238171127250cc370849d01f22d441ad837306aa548c48a8b9286b7372c1ad4b5182e203e4005936306aa548c01489158e3a)) (q (ReplayFast.packedGroup 6 0x9cc83642b1823e00c44fb82b10a3e0f341598b7d0b7a0c5c20b8db71e3a06dc7d095190579105e0f481e5082d0ace01889f70562148c06d8213127e0acc18b849720da128400782431dba524c83944a1806227dc158831720da16f478e802d03d2079c32a83f10ce24aea24bc5bd001a07941b5c057092d0c5e0848f4b22fe36cc0f2827112d50ace06d803113ee0ac42918213127e0acc1f881e7062e04847a58f670fd20dac4238655162a19b46258bfd0eae36f438784f0862f0ac406d803113ee148c109893f05660fc45ae831706d61ac4751865486d7223488d9364862f0ac406d803113ee148c109893f05660fc40f38b5d0a3e0f34447811f20da309c35884f107822234121907709420c5c3bf882d272d0ace5ae82b101b600c44fb8523042624fc15984f1036a147c1e6811f06d63aa46de80571afa3534007866705be4aec438877d17110dae0f481e50d620daa278c2c124260794333836b9e9641b2159c03113ee0ac428f8749184e1954834866b06d64aea158c03113ee285c0da82b3055236dc28e8b7d01b613ac27788010426047c50b81b5055200c44fb8db717fa211458a8c4b161e39fc6a88b0b1a362c5c4b78a0118b60acc278908b00da12dc12182b116ba4f0c2cb93230a92048483486cd20e61d5c33e87130e3a14cc8e287b3025223d4a1287e50fbe387a299c0250a660c8c42582ed14d615ca278c03113ee36dc06d821309cf24fc5be40db82e2084c01889f707aa149c49e811f09e203e406d851f09d605c47fd8add19c20614761808b01b9036e01889f707aa047c27881710a3e285c27584e729da0b546e5836f01b60d8c0bb877f207113c61ea8171006227dc28f8a17036a0aa415985271b6e147412182b11d5224f41098b5d2882486c7a5805d023e13ac03694330dc203b47c98dbe85530794154931285670acc278485f824a0b023d5c12f29051bf65da8bd5186a09bc2f9918d11c2101c942421984324e0c6dc4699a8b24c7a19bc337044d19ee0c083ab269116f61148227036a079c1f8454f8cfe480a24ec6e11595105e406906c88232f0c58443df8f9222ca19bc1e903ce1a641f842138426047a16dc71d21e5092e4338898842700c412581e903ce0fc458d8212848f346c3124213849610441ef81e700620fc40f281e9048e24e4187892f100227dc32a886d082e084c114806d005a0cdc78080b701f215044d6867a842700c412581e707e227dc0f4865510da105c1098411048e0f7c28d8939061e24bc40085bd16ba545c87882bf0e3a0494833941305b510460f3803107e207940f481b51d121954767906d10da003c01992ba87bf092c0f3803107e227dc28f8411036a0f7a208c03113ee147c25b824712720c3c497880104261044670854f0252127458a8c4b0dfa1d848788ef50dbe1c64425919701ea4d2237ec24b082233840f486fd00da50b40c246fd8496079c01889f707e207a434ccb5d254512761238939061e38344974411848e24e4187892f10025272125c24712720c3c4978801093a12dc28d824b08220494a4e854f99c225bc7e044118a9e091c24e851b142e00c44fb82bb0d3236dc20889cf01b203941b646998426153c1238939061e24bc01885bd900209345ae80bf108a43c458b8b150e261c646708c4b23c21d8436f91091096257c07a91968a9f127450b8247096e24e4187892f1002084c01889f7036a3aa46db806d16ba211458b8b0b161e25bc68d8d510b2e166499184f10a3a0ac412185490e06048490d45498aba2004297852b1b7e1c7409b8e390c49147615d8c2704f913c61568214893b091c49c830f006227dc12582c10782037c24e84a120ce06cc78e8bfd1b7a00b46a68e8917120dd434787db0faa18fa250c16f2a223aa45fe822707e206dc59f911a823b419c0b2811d20d9127612582c10782037c018824c892f36dc1138f1d036e06d4007865507e21a5c787424b8e1e091c49c830f125e20048788212848f00c44fb8523142e00c44fb8247036a0f7c6db824b16b90f7e0f49146849700c44fb8213142e3f4c12382b700da13ac27784b707a6092c3668e890e0619f41ea8801108a2c5c5878b1519c225bc6a88c4b0b32165c3ab852f0a564c8c389884b17ea4d24a23424b842600c44fb8fd30496285c12382b700da06d41e9946f1a9a3b3c32a8dbd0d1e0f5407684eb09de20044228b17024233846df837b826e05fa15bc1b51d5208a40f482a916ba1ac413e42479fa60f4c109824716ba0adc045908a856f515427784eb100243c44228f010e3a1c6458b8b0f01f203bc07a8ce11aa239fc84591e1278647142cb42479fa60f4c2758a1709de00c44fb82470caa06f4a3786fd045203e403683d510023c02123c2131fa60f4c12384eb142e13bc01889f703d236dc1138f1d082a104403688ef0d9a0a9c83389cf057603640728374854f1c7409b8d2e848f3f4c2758a1707a6084c01889f7048e092e3468c2728de1952123c2b70e1e36dc1138eeb082a01b409b92cb11dd086e6138db70ce63d92109c93b006227dc1098fa10de651ba10bc55712c908560da849c842724eca7891350ca906ee07680f9007500c62708247006206ec49d8b1129d64f9c16041bb842a047c109824708fa06ec10d893d0a3a0a9c1de8801049604dc6848b0d162e2c2c5ea8c3519c2) (q (ReplayFast.packedGroup 6 0x1b4c36f940911de2a9442a8b2d1aed085e0d58055125e1b947e14215823e00c410a821709da0ac484883bd13ee24bc1aa84cb01da3d2c090901310664b22265c3551e91085e10a8031023e088c10b84cb0b0202f407685c08b0304cc4238b17162a33846258f711a6e3fec07685fe8997085c018811f044604cc10a87e50fd204842e084cb28123a9c2c085ff8bfe1d7a375c6cd20d117fe099871f0bfe4d4a2c0d4130b0254722ffc7f12202504c2a18b5d1456400c30045c188ea0f34a7684e90a3d132e56e8ce10d4e51147b88ad51cfe2b5c62d89e30fd204843ef87e5026634dc03888451a321fc43fe80c326a63364150914509962c9c6d242178062047c1118215212a0f3410b8add15ae338462d8f710d4e211c42281f901e21f9c6904217823e08543b086cd125e085c0184533aa0e11c43f8927d0b4d11c6831800f02ce52e210ac215006206ac08f8223111e0ef44fb835508e2410458a4471908a1fc41b992c91e95085601881ab023e088c7ae84df08e242441de893f036a06ac7a1824f27b209f413c8e890e0623940768db30d261a343478821225a08543ff8dbe856313b4447421ba73217020dece1501c20ec208fc031023e06f40d58213926a13da0dec031023e02f402a80ed08ea0f0c3a681bd0ece33d20dec031023e02f402a8cd2823f06f4357821b126a047c10d81bd126a297401881350562084c38294328427086c0de86af126a084c89744978e76301a158c1bd04361abc57a421b837a00c40d5894f043624ec15881350ffe1cbc6848b1716162c3c6708d1b187239fc0c18181037249b403e8071018e001c53391d1114e1b145058ab2856300c40de81ab056226c404d8927077a3d2c79544518a8217fa158c1bd006206ac10d893b08a20ac44a744518062253c35787e91bc604347788e22856301543578d97108e01b403e8071161a2c5c5878ce11cfe060409382b1056b39c42d342b19296296c5e18bd50dda1bf42f98b0908a221fc44d917511920c7210dc031035642420dec031037a06ac10d8031037a06ac8488031037a06ac24b82b50a660494158808b250e365c1de8b1701da280465b87670dd6111c28c89f7064e0b9c1b846eb856200c40de81ab111e3d7426f81b504f208a46be824e8a670ac401881bd035632e40188d37037a06ac6b482b58fd20ad224bc2b1006206f40d58cb8856300c40de81ab05620ad649d9090856300c402a81bd01160ac40c28d97225a265c4cc87e50fbe1fe45da89fb1cfe33643bc83371cae105415a826f04d604b4093822f12be00840d28323065210746d244158dd623446f88898866f129c25788d31b4a114494942b5811601546cb87df0fca44b43fc8cd9030a265c61a8bb51cae09bc135822f045a0cdc15a84d525650cde39688f925550ad604580551b2e1f943ef912d0ff229944f28779030a265461c8ce505460ad40d381a5256d0ad60459299009e257a158c031037a06ac10dce132121085e475910b11de4e6420a84e8837b00c40de8135126a50cc69b8e11162a35c48484213a5ba301a0decb7d126a047e39f876e816f1fa44234031806227dc19b80b709de24d429140b7866e125c01889f7016e01b443840db9b4e0de205bc337042e125c158811f006227dc0de81e9106e1cf478e80db016e35f402b89ce81b7084c0188337037a27dc41b887701b6047c493821b024a04dc2e4928c843720048694213856221dc06d82130436047a0dec0db10ee084c19b811f092e0ac40de82b5043703e440087e912ad06f619b8497006227dc7d081bd1a62285a0dec11f10ee0cdc5d181371f42036c1098497056200c44fb821b1b6e089c0de86770ce645fca8880e31179086e08f8877066e2e8c09b870f01b620041098217056200c44fb81cb03ce07941f883f30a461d8c6848533162e2c2c5878e2319c2346c61c925b02fe189431391a901de03d42d58da5117a32942b18e92837b047c43b8337174604dc7d080db0426125c158803113ee36dc4b581bd043619dc12680d901ce22f629985fe90ef00c44fb854890e3089c41b81e715f20fc20decdb7058206f47d044e784ce129c12043378562047c10986e5042e125c01889f70ec22b7467084e7030a01b4045833689cf084c06d811f042e0ac4372876115ae316c5cc80ef01ea139c43890ed178601c40978c8890e3139c43884ef006227dc447487181b600c44fb88010a9313ac44744e78562084ca1a80da842f047c4b2855700da036c158821306d6085c07684e7071353b450b421781b621c41e68dcd10022594036811f092e0ac41098217108a2c3458b8b0b161e2f546708c391aa205fc09b8ba3071221dc72384e70fd217bc2f984b70a5620046f986bf0a92165a43bc11f10e204dc5d189651b72125c158803113ee04343b594ed2a1d21c601889f710db13ac6894497892e2d72338c00712be2f0c4c6877921da1fec0a4449781b6125c109811f0562022c5be836b8dca2ea463a901915ba2b5c3f287df01de03d46708c5b1b0234f4422836b0b2d18be31785968a93200407c86ed0a66391c297852b269237cc33f884a8a671fa407c8bae8a3b0574278c357075d125e24b84e7806227dca5a44a180fe00942cc449789de036c10984e721150dae3cf8d6a862f03bc93f42bd8b7a00341b542b39b6e0b041e0917f00ae) (ReplayFast.packedGroup 6 0x5142628ce719623ddc5264eb7822a503c0c8824321b13a8e07b8fda9ce30c1404e834088bb1fd422e4e5988ae112c6934e5190060e32726c44b245938e650c8e27948213726f1cbfb1a75373634e82c29b6f3f9c567830506d20eba6d9c7e518b9361e28b85151ad612fc2608d869b4f334c0c2818100f6364e0958bc29b0f0efc7f54d6b894a12ac6934d418026007418f4d3199221de2690c0110026060c0578151031103fe4c580ff19a6257a67ac2d727b5334e0378d4099871fec3fa8cd8996f29dc65b8cbb894a44ea65cceb50f0132de53b851324be145a619c3bb1e9930a61dd8b910c11303e6558cc297830fac18c8eb4975f0d5c930496592ae03dc0788964967f00b40594b1b80960c9a1afc37306ee0d7c50e4b1186ae3584197836e95f3169c3cbc5a90aee1e5c4264af58c123582577c0f712bd2b2e19387a110892aee3fe884495631f9c42349d99af6358432387b513b12a661df8f2a8f2f17544128797063529de225928094d3033435f8bc094572004901431386aa32646bd92c905ce04947a5818306da0c4c4cc42db8ffe0b6a2e1c0c70b85284e3fd87f51795282e08c86cd0dca065c13f819301be43624fbc7ff026a434442149b182120f341ab81611ed60db24c6c7110da21d724b2d349194a01bc0c14957830a060403d934892a31c746c3492382562e5436a8bf4920f3e8c7bd86a3101923e62d788a715722aec5aa8a9923f6236431284a50e4637aa47acfed05752396098817e917b01cc03f836490e301cc9a8441da4d2389a05ac1370112060c6418a53133235444ca8c691022131c1c7851505ce10746a4844706820cf405a91c28a9b2004390854c8f4b13bc2ffc74b1d3d0f6605783d9197617fc01981068bff002405783d921b6407401a831b0aee168a2c0c3d30a6b436c7f28111200d13962bc81f6890f0e3c243838a82072a6458a40cf822e065a050c0a10446200c38f90f1044502861e980a1019e00c427290d91866517408180df04fe09e437a81c707da0fac206851f0a4e141c49a40a1819e02540508c671d6e0f640188fd901c3037c070827f04f20db437a853385aa071a272c0cf0062162c7d281150325127649a8a5c891716b43928624819f0f4c08a8196817b2034351923f0edd00c601880bd019e17fa17acdeb11462c9c87d82f488d71cac60743618ffa1e9ca1240cf88d6033c05e83d31b9a00c429980cf017a0f4c6e6849d06c111ae05e83d308d602f41e98e91017a1e9223ac8e111be216c42b8cd91b4a08bc24582a0819f02f41e980cf0549116e31386250ac6157c2d6845a854b408477381051845033e2c087ff00621cbc1b080bd09ae0b1c60e80cf121a2d8c62d8f0b09c9033e05e803106c216041638c1d028a1ffc39780cf16c6356c31282a50b621392152c03106c216043ff80cf16c6316c318872f028a356c312862716ce25bc45488a71156135c23a80d307221e9c1528bca88eb281c152ca831e16170a067c361114e22ac01880bd0b020b1c0a284d70ffe1cbc95c90c110f621fc23a8a9b1a36278c4b78b0b0c6233643bc89b312c2282429a81e105fe0a941c880cf06a511d601880bd0b021ffc3978361257221fc43d84d7218222a445388ab058e0514313862508ea26dc4108a1318d2278458585350c6207845e582a5150620f406887e90b8511d61b088a9006202f445385810ffe1cbc95c8e6f10f6135c86082c7183a11d41e98a6f0ef219443f28631161a14d42b885310f220b141a1482192c22824069839100a60bfa069c0d306a518c63f2883c8a6b02f401883610b020b1c60e83d3007e3f9c0cb42c7828a135c3ff872f28a2509486f82ed05d22c5c585896f1a3630e41c686270c4a46a4860890d0f92034c1a98a0314d20fa44a98ac30ae20b1c29a8ab08b0302f431844e5817a457a1b0c0bd07a613941b085810062149c709850512751e5656287950ce623b221cc439068113961b080bd0792147c2728f5d006211aca18819488d7308c0828f2a828f0a7c151822d028d0d8605e89f708ea11ac438809f1846024c41083c909be22441b08ff9075d208605e8871184611d403689f7088e16044108801108a2c5c5008329058a3bca438c9f708ea160405e803107a621c47098b011f5e27e4a45811109323e12438c9f708fa1604018887112764174848872f0ffe135c0a28d09162e2c2c4b78d1b18720e34312890d0f96034c36283df10ef0d4c5048b4a90e302f431880310b021c849db4821806202f42ffce13289d160605e83d3212914cea6b802e856336f42d242178fae18fa10ad4091095047e0c0818500fa2e2a05ec031023e088c10a8055017a0ac42c08e7303020614092812d024e01b403e808b12be085c37191090cfa1c6c87887f121ce170479a42178062085402a811f044602f42c08181030a01f4265808b1ce60ac410b876115ae316c42388450f764244497950917961f9c2e08b5d0a651606018811f201a16022e0c5750af254522c0c11f19062b5c3b08217056213b49bc44cb825a049c5e142b18062047c111821500aa02f41588ad718b62b74670818500fa0604096812712be21143f8894b13ca022c7398a01042e211c3f49091127e441457742b1823e2ea410a42178062047c10a8217044601547b88e11162a320c56b89991cfe06ac5d487610d9a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x5c42898cdd0a2e122420d89c514820fec9a484dd2a123cac791cdb30ef10fee4e483fb1b4927164e28a1907f709041fd86c911b92fae6208ad517510a56372820717d60a549548f2297d7081c024820f083e1b945f580f501f203bc5e1817116122ea45698ad7186a316c66e8db3203f19c44224beb840e083c20f86e517d62ed45698ba897d70124133826f0192129c2578b0918c626d432781e2945700c4515876119122b4c56e8ad7176a33840558d81041e081c20f8beb061e3c8e02a828704cd2fae0248133269206144d980ed01f2078c33e868720a528ae01886d30dbe3c8c6438183132a26646348c41041e081c223841f0d0644244b08d27203e2fac703804f090e200c5154beb806207344498297068e2fac1c387fd02d60bfa80fc30f0e4224bc8474f238dbe1b4c018901f061e01540938893030a3c8c103501f8dc61b7c36980312692212c33e901f040e26fc6208c831b022b540c2875f01da19fc829c59721cd407e33e86e30d061a1c3af8add15ae33846c081850b2e03b48734d958fce0b4a010c4030042365264fcf9b0cc2327a6d0c4c5196932161758075064d2c1e043805502f51cc6150829b03a21cc21bec461256105ae0b580310fe2200c4008b07190a10846a0808700aa04cc0bd89991cfe27ec620899519ca265c5da87fd0fee119c73683b3064e0ca41c082eb06fa1b6472b9091095e417a1bed01f234242aa0b5c0310fe2200c4008b07190a10846a0808700aa04cc0bd89991aa227ec620873f1b421bdc3b489491006021c400873f0fee1fc42cc85970aba18fc54485c902d600fc2338fb306f9368664287f11006200458384211a82015401887f71b422c1c64284210fe2200c4008d410062252440188010e7e1fc49f2857512aa414c5444da1810e04cc0bd89991aa2310423383b31936382463c8e1e9a831cfc017876f0eda35046038ebf0d2222dc48f4d418cce1c3401744219006108401786e30ec22b5c6c08c5b15ba28040558803084200bc0188c850fee119c5588c7906fa1602210c031190a526c6418ad7010e266473f813300aa1ff44008c87279a1c5438d8a29154a2c948768d970f0a1082642cb0700622004277849e960f00c44008803126a24bc3729065160e31d224fc80110061d2c3f88da11b320e0c221800d02ca4cfc15f43838782127ca024067973221148768801100600c40439069190a13bc3a58067024a0e0c83182c10396428c10689bf190627f46a09022a147119c0184067a1da32140188acd1002200c0438183190e32244cc86e10d6e35440338737212b19fc2cb4c858062021c0999445190a1e967538c8723723222033c80321da2b344008031010e13bc24e87a500ce060c6438c8913321adc62087370d06119c10640679002200c3a587f1024a418c16086470022019c0075091894e41de117826aa0d3200c400873f126a211c3f486f90ed9418e87687f7099604a40978670a0bb2e64820cabb0ef240e63fb8844a04706040c28129025e493a806c50b098612f419483fd1b4937de56b8d8115ba31ec50080ab08c24ac4046820f29d20c9c1ff847f0702370a4adc461256202344ad859729d229ec23f80ab1402083c106832707fe37da79fca5114a629546a88c5b1896165c42286170ebd14fe23094e90a7e193c4ad453f811a118462194e914a231044fd8d51041a448c2cc85970042198429f86871e7d307e25686ed182a1fa460f50078e5618927fcc937226a301c7624fed943e318c30285b1282d3f6e263934e943b28747ed8fed07aa1b84223876115ae2b446ad8c39200e021c03d806f1ff234fc7a4893308a61c74a1f50078dc228743b08add19c23f6c7f6900303093ae675c8342a0070f5422380ed0a3e285c23394ec9ff301b404391be9fdb1b847a4844b0ec22b746708c7b1bfe287c6d2895701ee3a8c9a4806f19113f6e50e846504453f4e83393b89bff12949444a1d943a37fc0184eafa3c23a8c756c181030a04a44384dff88c62f9a50ec0310dc23abc756876100623d242238ad315ba2b5c61a8ce118f6356c28984b7097212fc2638a1f1b4a118c05883d1143a060c0c0806d01da03dc07880f9178600fc023834305ae003c2ff8fd30e1e20246ff86269fa7090c40c82be943b0f442238125026e04a49a4874b17de004407b91970aae259c2e683430aee2872756c0311d5e12b428584a50dc23d24415844d143e369476b8a0519c23f4c092813702524d243a5801101ee4ee48cb91671e963ab40074eaf8dc23d242628133089a3abc2528a1f1b4a28143b08add1fa733844b78183030203dc0788bc3008a4eca757ccb31d5d3f1e1dd900924713f0639793fa97e72244a3d43c590020f145f94f4988b23d227d7c6ed04dd3e4e04c81e5044d3dde8ec81631eed3e1600c8a329eef05749314f6585ae003a7a6c169104a4a0a7a4c45f00613cd629687909e5749e46b58f1d8a26145c25e84591a4d3c3e69293dc9deb35444fd927706451b1e5da8bd504d617ac36382409de7112428a4ef1824a06040ad45bf8106522211ec64d10ce2c64532894b195622c42df823d15513bae0b890f10ffe00bc3af8ad51cfe2b5c6c08add19c202242cb8c871a7a447c0c280c1003e4712774c13721a235c275dc4c71a8932b62638cad1d8520c600482d710620c6a673c8030e3e) (ReplayFast.packedGroup 6 0x2c3c0cc80ab1402354473f820b088632141948597164e2f8434381e3094234aa1cac0bb072a0f240188119032e064c835858b21ba03fc716439580620e5405d8697118305c423380551cee411c7818c9b13321f7c3f287a11882354473f8bcb231e447c4518a6123991a5e0188467011a1be40908d4d0332083c4df8c831b02061469b8d3d0d2e447a1cac8c102320e52460c03108ce05c427580bb011a230463b89bf16722d541079183231e08345f088a1039621e43f68d75126a1d0c775c383185535d6233887b0ffe3b8c89682d304ba097c4f292db14c931de233808d1906316c4fe8d811cee34dc69e8847108a2e6419484a101de1f7c33848c1877a05c4018846709d6023437c8121111e27e46a6840d126a066423d8419086a1fb46848b17161e02ac5008d5104160c9ca528e2f1c9246c23f6cba3279d02ee01887ed0175218e7088b1517311fb60b8808d08ce1fb401790330e3e2b5c56a886318ae360473f855f0ac21664451802323821ecc3ef87f50da234423f6c46702e202341b587490ec21d7c3f68b17167a211c46888a28fdb338405594ba8e932b7456b8ce11b02060c0c28d3d0b321a5e09392528ab31c84775887d1d05110e1748f7e8627091415c8370817700c4046817101761fc423387ed09de0c4c01788030792055c7ac855905ce31da189c03108ce05c4046836b02420c4c0339065162e1b340558d74862705c4018808d06d602ec3f684ef08ce1fc41de8313088644fc683835714961b348398c890e92230409286971251292e09085d30c0519de33b8fa888870ef427780310e9605a46b3906f210601946838443272d1fb60b8893f100213aca60455988ce0234107820d03960b04387875f1d06218c56b8ad50d0a10b42b18d811cfe078c2cc8be11fa226bc01187ec817705c4018808d108a43c458b8b0f162a02ac6a88e7f189616642cb8ba90ec219fc35b8467164e327c107405781fe02ec02b44f1926a1d3202bc05701fe0ef41b98a4b05aa527a05dc6f900aa00c416286f1010e119c19489ff1c2233a45838f9d024a02ea02bcccb077a03fc665906b0ec61d9c49a80310df205c402b84f1024a3d140b08167001e004437c805500621bdc6c88181133243446208d511cfe022488f85970ab20b5a7a2c0550ffe39cc88689951a3649b42ae85a689e31be402a803102e202ec3ff8f03244e449c7a240bb80620b147c780891cee26647b589fb08ce0ca202bc6f901fe332c83580550ec624d4018805709e23e3c05d8f6a9f1f364442985f51f1d13c601881710ffe3c0c886922705aa331c7ae84f080af03fc01680571032003a835c3c90326065c016889099971be437b80ff19960b1485284ad227a53a452883bf13f6065c036912299971be437b84ad034e274c5da8c83149e332a0d3c6f900aa1bdc2568d910cfa1b348488e5704d6069c137503da7e22c5c4234fad80aa12b42328517149e294c5da8c8320c2428a6b6c7f10ffe4fac32248c7895a11946cd8a4f14a630d462d88e1232a463442b884b20d220fa1fcc7ff0d7a39ca07fc0ff23e90e560ab90be87270f04160822b024a3eb413540ff8de20fe47d086f91b2203fc0f483931a4a0ddc160839506e90e4e0f483ed280a0dd41c9837681ff40f437b86f91ada1b348358a4f14a2294c5da8c3513f6320c62d875501fe42e40b8903d0dee0fe437c8d6d0d9a021c23088c71cee34dc66e8b9901de2114193804b0ce1231e04381690de23e846c8867d0dee1be4366817110a615d42e4864723761fc43048783118d03fe6b6817120d6293c5da875514a6316c6418c3519ba42e495f8b9901de03fc69850b987760dda835cd6d20d540f61fc815710cb0efc0c943f987f221927b9d0d90a8a22440c84c9588ca32525adc18709921cbc3ff8b5b14990fe637c86f71ada0fe44e98c83176a293c665803100aa364473b894900aa0614739806d21a1332e37c80550dee061c0c081851ce6049ca7c806d207a465c91543f98df2015437b8d6d1b2219f4366909104d609bc72b91f5034f069c4258aa507f20a345c580151bad0fe60c08c971906130452983f9143d069e37c86f70d9a015413590b9186a05c472b826f2122364433e81a9033e198c0d388e111ba1f7c7b98ccb116a04b45a283e90982325a7b9c6f70d9a1be402a826b04de067c5be822d0de236440c392e514a63e746418c5b030a05c403690d110e221147788f72a1a315d481e85a50a86182285cc055132e293c60a828d0301428e135826f1cae46226b6c4ad23e9231e23390d1107e5434463832713f629446cd84eb1b3a435a463c46721722d9c5ac8b3d1cda0b9c8518d9b095a293c5288d6d176a27ec463885b0eaa0ca416989e514ca21ec1788909097a32aa86bc24d2795434658b90b9940231ec1938d9b05ce428e27593cb224e0932847c7f127ae05c27c7cd910d463e3a834c7f30ff233620f6c1ed013201aa82fc7e718e91b0e3618c6287f7106c37284ad176a0fec244826887f71b942568bb5186a09bc13480c307f5414e36086c311ba2f441344db386a60e2a5f5c049041927163728e9887f727141fd8c6314821b0c364875d11be36cc56e8ad70fbe336463d8c5b108a542428987fd09b90a563728beb052a00c4256876115a62b7456b8bb5186a31ec62d826f04d203d402a80f901de)) (q (ReplayFast.packedGroup 6 0x136c0458463174605a44ad8de901da16124adc16905de2e8c02586f70076136c045846302e212dc23f85b912b612a46d289f30b0a03b47118c9b1e0600fc3d083008b0b012c37b81710c0638b45d085c90a52161488f86471aa21fc4587884492b72e8c6d882c103961a4c32a820d0cda26fc6a68c8301da3fda177c03b09b6022c23181710cbe4ac43af847f0b720bbc8ae941b09ba23064ad8a410c2e28641fe8ee285df00ec26d81710cbe1d84045846311820bbc1308c3c918300ec0b884db0cbe1d7c3b086b708c6022c95885b908fe012c46084dd1482291c5568acd0dde192c39b44db809605c426d86f70cee41d45298c5b1a1242065be8be2a0eb05c401d804b09b619dc37b8df703b141bea7892129bef022c23184a3095214542dc8a19148213746848b1719c228046bac08b06521ffc28a8f011a8e34dc806801d018232925f1c92d267919de37b92e089b7022c01d846302e2136c8ae8f3f154611fc2dc84dd148228641fe840106524ed484b44db811600ec23184db14a2294c52a89fb1aa2320c6258329064e165c69b818509431d7c250867f01820a0226dc08b007605c455182ef1aea03b40858f0117c607944828d6685df118c0458aa30b7211fc2548a19148213741778b17161e2c545008e7f1896136c19445b98846109c19393b511410bbe4228aa30116241493c85b8809700ec231817100960bbc6fb867721be13147acd2e9162d19de6fb804b0cee0bbc01d8119077e332c810808d239238c26fbc03b1bee05c417784630096437c7a2d14b162d3a0647088df0d8a37aa6fbc04b10cb055c08c8864965f0efc840467785de012c017803b0cee1c7c9d2467782e200ec025802f05de1ecc231867721be2c5c5858b0f140231ec68d8d511cfe4b8c28794a5164e2f8445084b9098e349c6d28b2f1bee02147d391b49bef279c65282d3027a0c8483a91528f671b949cf467782e200ec025802f0f6619da525c157283246146114677822e00bc0b8915d27f25062177c04b005e00ec2318171095a046417786770df23534431898f898a200c4284863877e065c0c9802b112119de38f8df717e10bbe025803b023212b401782ef0df2353413f824314961df433b8e2c85df00ec25584a5009600bc231817105de437c58b8b0f162a280473f8c4b1fa22f8445188a111aa1d5c38e87110e2e31cc8a989e5064e0c8404282d285df00ec256804b023200bc0b883bf0f66518c0c6404b8076118c0b8808b1eb20bbc025898f1ad612b425284ab1d0204846d28cab064626844318ceb1e8a3e6c88f8a7b19c202ac63d8d37041a0a4c63b4863826a1fd43fd818310c61de27acc03b02e23d640254fa98f4205c43fa903525b13e3e8f489a49eff1be497041d982423bca025c08b08c625747188a5114a627ec6418c5b06520c9c69b884717322b2c00e804b018207627acc08b007605c425681211d021be46a681991e8a2df47798ee91b613d1604584631deb28d4469884718b626fc1074ef39a9a41b40db81b502c63b6e7d091d89d0337dc4238c75161e235473f90969bef234c46b90971d021d826bac16923e63534366907329b634ae25b920c98ef118428a4c5789921ffc8ac4c0b99c207e40c24ae989823bca4c7d445026613147088c8d162a35ac82e432393e6022c422912d162e2c3c6708a01064634da177c08b0982112428a8de914a2294c4fd8c8318b60ca41938d37108e2e64565801d05de049c0ec4323825a2e2c00e801f06463bd4180496d8a2a32c452988d71a1521a60e18b168f6702343d98f3f29d10df6400886881770234230837d01760e141c0896c918300ec0b8808d08c2197c958875f0e3224144ad8845225a3b8c58b93ab003a03040268d188eb71d6c42247b38956129404684610cbe1d8446b8847162e2c3c0558a011aa21a5e6e183268cbf2b5c6fb8eda8b733694a8190688ab332346eb814901ea263a247c789065110de3ff8845225a2c5c07780f519c231ec6a392c080cf3f5490a403b80ce00ec49d86f70eda00c43b8868d0d6a19ac247403b886e00bc01d803108ce019c046871f0ebe315c56b8ad51b0239fc2cc88a3004619843c58407231510de21b803b0062119c033808d091e07e442a8185114639fc4cc4523967a2ba459d443780ce00c401d84670ab224bc04681f91072061436689990693461c477403b80ce05c4187803b005e200c0188467011a3b8c6b88b17161e28046a88e7f0b32228c7d98025086d00ee0338171061e0d242dc84ef0e8624ec37b803111de00ec4758523081e388c090838303e211ea2dcc1710062119c033808d10023b8c4228b17161e28046a88e7f223e12844518fb3086f10141cac65f23150d260338171061e00c483286cd01761fc440188010e9613bc49785231b3210dc9f040bb811a43c44229413225a2c3c58a812f0252354462585990b2e1d8400f867f12be4fda033c031011a05c41ca846700ce00bc86f8803161a2c5c5878ee31402354473f84431f4e16647178b27114600943d991cd238222b42dc8a5b0fbe1f3c1a48caa80cf05c41ca80310176526c4608e11162a019a05dc0bb0062119c0b88395011a05ac63b8f032826211477189bf167203bc00e812f161e083c10688a312be35446058a63239902ee05d803108ce05c41ca808d0df204840338d4d162e) (ReplayFast.packedGroup 6 0x1260b883f50432022462c804922ba383c7748f3f0a2a11fc71c404983ae012410c8c5901120fd43778ac720eb11fc6074c5987fe100451a4ac7811214546578cb514a2294c35b8c41190608349e991e127911bbe1f183e7249a12fc62c84b514a232d451e8c410d6e4f4c56386ee83af00ec6e240bb884a38e2024c219011205c41fa803b094a12ac02486eb03ae35ac05d8a1e8dd720cc27e83bb0293476c6194049895612940248d6b0292369210cc17107ea08643759075100635c44288b0f08fe12fc73f90a3981e420e20088a2a0eb1bac1fa8219007641d2814c27f1a9a091481450758e0604845a8c3bb0c063cb47a785d28dd705c41fa821922ba00ec0908067048609147fb8993100635c437590f1162a35ac5a84ff788da11cc1f8421980763fdc83a82ef043211cc925507582e200ec1be8dc49fef05c40908d2b06fa019c12286eb1ad6302c6878845161e2c5473f8c4b27511bae20c84bf07e21bac65a4d2b82d247cc6a686cd20e634ac65a4fa9803634627accd2502c625aa707c08918b23cfc28a8425041a26fc6418c5b030618744224c59995e1d7c2128c5880cf04840334dc58242104a3c6c0490112131c28a8caf196a294452987130e323104641820d27a64784703441382d230a43c640498112130c53b8de9195e32d45288a530e261c646208c83041a083c9e981830092006ca0341d7897e14546578cb514a21b4436e8c4103ae480a1fac1710076111c232844d08260fd45d98d7511fb3ba46b88871162e03bc4cf43f587ea104c38181210c0609fc6a688fd01ce174a1fac1710826113423283f5088e12946b58a1f017621c405f8993100635c48788b1516a31c5c5a8499380763f1a209c44d08ca05c41fa84471326104c10c84a3176635fc6938da514da37dc0898845162e2c546708c4b0ec2098c6e241138ffa044c6874df7908e31d458b826319c237168cb81290301044e3c3878502261d843af91090d0219fc44c8dd50b1d044e56b8ad51b0239fc2c78113170908663a5803b0c5e0bbc10c82b72495104e0b884130946349c6bf8801108a43c458a871918964a826bfc03b1aeb28c469bc3bb2011104e0b8894700761c0c3178c0f08fa23bc090866b082623ac9ba83749327113423281710a160fd425684a51ad604846d28a1f017601fc438814913264d246058d0f108a2c5c670896f030203141c64d0f8fee1ff43bc4c0b8fca215c5f8884718ea2c3c8f78e7f0d0222624c9c16909fa47cc906942e8293477c56b8c5b108a211c3f290688183211478090f1162e2c3c58a871919c235446258d3d030616643b080c127ee264c0a4478d87763a74941462f8e063e4c93843958fbe477c3f98d0e8177012c3b0875f11ae47bc33f862f108d012e56e8ad719c236040c181851a7a1664060801f178500ee0b8803b08c6012c05d83950f1a00bc4ad86f7181624b4762808d29d232545288a53188227ec6a88c5b1fae0ca419388450f1235c47d44c0b89923d64684478d872a02ec025803b03f225721cac0bb0076118c0b88395005e3a1c1ca81710076118c05d802f0b0a012c33ac92d0dee50a490845858e3e1d7c6578bf121e22b5426084bb0f761fec73f88a308021e146c443958176012c01d846302e2022c6058b17108a211c3dd81f9030a37a44cc84c1097627ec1948acb07fa1e246c440bb8076118c0b880bb005e16146b88b1718f6145c0b880bb005e00ec2c28d71161e39fc6a888030096118c33a808d1dc6228c2cc83fd0f1a00941ca467582e202ec017803b0b0a35c45858c39009634dc37b853f023238b45be867491db215447646758ed64b5438786751b8a392a69bc0bb02e200bc01d85851ae22c546258b0f1cfe2c5c63d846311461004597c80310a243c49268761283612e438886978cb628822c2c0bb005e012c01d846302e21a5c597808d12b61612597c0bb165d2ab69e888a292b7145c5288a5314aa39fc62d8c4b1183228c4508845108e1d7c3b087850cb61fd438893308d2f02ec017804b0076118c0b88b2f011a10dc2c2c53f1a121ffc58b8b0f1dc628046a88e7f064e3924a528599114633ec18080252442473226dc7ff08c6136c25e88508a7f1d0c70744db811a34243ff8b17161e3b8c0558a011aa20ff434b4437811a118c95885b922ba197c23f84dd0ebe506c46041d9836e4ce205dc03b08c605c40ec80bb086d12862cb88a31142157c2029152886f022c2508516817705c401d81d90116012c23184db086e02ec25094e5098e45ea26dc08b1dd110de025867703b2022c01d846302e210dc250ca5114a627ec6418c5b064e548469b443783b2022c025803b08c605c4551924d096e131c17795231766098c8118f0113320e0498142ef8e961c0c08e82c1277207940858d4c83b300ec0b882ef03b24afc6bf80ed29d232543c384db0a7e05a45d1858483b30bbc045804b0076118c0b884a112b61bdc84081710076118c04582ef0942256c02584370dee07624adcf3f0a2d1286177808b009600ec231867712ba145c5288a5314aa27ec6a88c8318960ca41938597094234da177c03b02e2256c26d8df705dd136e0458a5114a635446418c5b0b2e34dc30d884485df0bbc4ad84db00961bdc01d808b08c605c40908d4d0332083c73489bf10aa320c4fe88ef1aea24b24adc2ef0076))) (q (q (ReplayFast.packedGroup 6 0x12f422c8da5143e0c5c0c0812b232d1e3689a8d911d891b7e6418c5b05f61b4e8f083171d590fee8348da486d7338463d8d47178632da089c17100ce044c1fd86d3006202241b58e0e8da700c4044836b10023cdc88688450f1a097c58b8a2b0156460a1fdc11300620224033817106d60c3a089c067009205c41fd844b02263ba4369812f02521b7c07a878d070a375a36fcbc312be471c5378a5114a629546a88c5b1896165c422875f0f3e19fc2b946d38306322464389990da61b7c9018d512129044e039807f0c2e22340778129192e060425f84b9190638445298b15238e145c422884714da11646938112911b01cc03f861710e2257c8e38a6f14a6316c4228113108d185e4018d7121e22c5c58a871719c2312c40a8ec287f7019c02483fb011211941fa851718fe097c65943fb82e20fec033803b0776264c27e8a21111a0614780899919061fc46a88ad723b6165c3af8e230c2e2aae74e8a38911b0fec03381711326288401d83bb01da03d474e8fc907e20c0c44689ad147235fc7168ad70a52506c6cf8814947320cc0b48de2944313f401d83bb00da2884711830502c60dc47fb834094430eec74e8fc914720fc24c9c03b077605c4024894722ba05a44c987f125060fb416a8eb5253e28c47058db9060a3aca4c9c84521e22c5c58a871918f6312c289851724f21d8425e84591f950fee0b8806700921b945d4883b18ea0dac5698add15ae1f943ef807300fe2ed46708c7b18b6305428b884508b20fec10f818104d6250e06486708e670eec9418cf506ed086649d908a80cf08640338aaa8433019c10c46eb8e8611b40f384fb16fa0acc850462f87760d02177c7432771019e0b8804900ce18bc37582ef01123ba4225917a8c5f012437582ef011205c45e4846507ea3ba428b8c7f003629445298c411aa239fc62d820d11461a0c39942ef8dd605c40338703009200ec938809903ca3aac31780ed0896492c69c82ee8c5f00ec381927103ca0264755804902e240a46a6846d061206dc31786550d22112c92584448dd7019c37548fd9aa2320c62d8d3d203e060a375c703007604845a88dc4872b0e543bc4067809200ec09080670df235340cc811d01120fd62328c3d0a2d047613f82431b7223f2033c12102e2012403383f508961b4428b8dff249a11646938c0b1a1e21148788b1518961d8436691ef1a9a1c5c3a5811d27711b465288a5314aa39fc62d8c4b108a211c66887610ebe1f9446886d10dba115e99888988897131c400915887eb05c4024808907ea112c25f84b908ae321c64486eb0e221c5c36e8c711441115e25c84bf011205c40978129070a1d6c22b8c7f1f52083a22bc08908ae287c5e1878d908a3c04587801f1ac91bae0448183190e32244cc8c830da21b746208d5114a6480c28b86830cfe115c1038591195626847cd444b991a04bc09485131bae294452a8d191882312c00d87610ebe081c10786d10dba107c9e443f58112250c3c684c70896144c6468dd714a22954097821f1882312c103875f23be1a0c060c9b703c5019e0908171009200ec1dd8067011211944ad837702d21bac06082d50fe24a0a033c1710242012401d83f512b6457422380670486264a1facd2b23e6111c13c8d4d048641cc6dc81e917f9012602481bb80761422024c17100920fd46ba8e27061e1bdc49d81bb1a724baa713c049006205c46ba83f5011200ec253908b126a21b44008f01108a097407780f5162e338405591e1041e37de5e18a2c90db21b49138bbb224e058c0ae8e23001e0b5c6ce4d75809200c41fa808902e235d41878df71c1f24bc01d908a9bef3cdc40082631e0135d60b8804900620fd4044836a87eb01241fa8aaa958f13841228b6904fe0afc02f810a95571be401d83cd024209fc1228bbb1f990fd602482198062022401d83cd02423d8c05dc3cd0062147c8fc8bbb1882091456a91cf04fd01260b88049017612b425486f704320fd42098ee91ae22c5c6708c7b1d86493407788711765104e01d81d714610fd60448465158e35fc4968b391559075e0b183050776075c804421982e202ec25680490dee086433b846506fa24b44778855146a228c12e8b3d19c239da10cc171007628c410c83bb082602242328d74817705c41fa80891556119462c8ee9158e35fc52989bf29ca083423f80ba9aff320c62d8d81030651844224ac788ca022468487ff162e2c3c4288ce1015635446a3820d1c5e37d2555c3f50112012437c817100762e8c3b68465024237146a6837d03323bd449643f580921be40b8803b1efe49c404c81e51d560fd46b88b1719c22aac47ed02908da42821fac1e51de63d645be82711ca901260b883f50092128c25488fd01122b1c8ae8e0f1dd23cfc50c8e270a292b1e47e8089009212a4251817107ea35fc5638bb31a4e3694536804b1bee044c3b08263221935fe47e808907ea05c401d8a310776104c6bac0ed221a37a43f884b723b523f6024817107ea00ec6bf915d1aea200c47e8851097e2eca6baca311aea0eec27e830502c60dc47fb4d7f809212a4251817107ea08645638bb31a4e36945368df7022621148788b0f162a39fc62588a10ec21a048844ac786fa493425f8a51195e32d473f86d30dbe2284377c6812405086601d8169146235fc1dd830503af11cc7fb8d2506e1) (ReplayFast.packedGroup 6 0x1b96024874900aa0a54061803101122ea43728ad315ba2ed467080ab0eaa09ac1379091290a08b40ce8dc912990a5601d80c3244e00c40448049079a05c45a88055095e129c14a8c3d026a05f44cc8e111cfe2c5462b893527da111c5dd88a31932234c9f14c578ffe315a61ec03b0092030c1e6803101122d4414a9227187a323649a883327da32645dd4c7d894e40b44df89c118b62ceca32883c987b00ec06183cd02e201245a880550062022425784a7187a315c0be81251ed6489c517d1271e49009e0138a2e98af26647088e7f162a20f431887df11a6228c44c845326bd30f60b8803b0092030c1e6803116a2129c25792270fe232645dd8531181704947b5833c8a630154044817d0a62266426a89011cfe369444c885720d114c63f98055011205f44ca899919ca354473f8aeb223e46442298da520d2215c2988f40852b129c02a803117522b7467080ab13c605f40938295271e40b412a851f03fe12dc2768721053d2d4606180310112012401d83cd02e21d2409a8a3915eb44c43ff90d29473012406180310112405a3a4c1210076030c913804913621d2437c827f049e367464c82d90c1125b68818c328e9300ec090896d018600c404480490e9239f2515c3cf1d3a3f241f88cdf088e119460e83408187030c08c803b079e05c4017804906e60d145158145098a200c85e4a2b818622b601d86d08f0f08bc848821f04d100261e7844708ca30745f9800905ae06cca5b4117822e44f2368c1192279069e3978fc12352034a061c049034e13140b880c30112119413b81f91bd1030e02481a7098a05c40f78787173e144c02a81f90da2030c515478782e201240d381ef147207e47b88999190638446a88e7f15ae2c546b88845108e1fdc3fe85830f0e1e144569409170a45846bb4a398092069c262813302e200ec25684a5095628e458b8ce112de31ec8f08f710d4e48bc68c8da5018a27cc1c683870ffa0bfa51cc4ad02e201240d381ef1ae241746b5924d0da228ae39f931a915b1bdc29d46dd9b4a294c9174585899606020d3c1a702e201240fc85850b770224232910d030a06b463f8de9133229ec59e8c591882165c45083b30f3e45522c2c1a7009207e401d83bb02e228c41828099072a04d40c08e11162a211468487fb0ab2211c3dd83f70f06160a2acc47324910e5618283bb02ce34dc7fb835523fe2bd20d3c1710092069c13bc08908ca06b453d8b17167a447c2cb8845108e228c4508be10d0a1e7c3ef88d3011e234466c83f51f5a09da0d6c46519c202ac63d8183041a0a4ca7241a782e201241ca81a7026a030c02a8e73207a325c64187e50fbe130425d8a530ab1030e024813502e2030c81e8847161a2c5c5858b0f19c231ec68d8e7f1a8e060c91785130a2e01fc25d84591a32031c06281ad0eee1fd43e7846b115a45545a741ad809205c44238b1718f648bc28984bb0a2e11646938b4b161a30d462b855910ae288c78d88e08187012409a817100761f943ef80c3098212ec2ac8a4f14a2294c73f8c8318b6060c4228a2100fe1fec3028cd90ef236944f5885b08b20b444bc8fd103591566024813502e248ac28b8a8119b211643fd8561143e211458b8b0b19c24fc468d81830c4621c42dd85c2818705c43ef87e50092315c09a8513191a325c5268a5114a601cc03f8ce51cfe316c68c884501861fec150872508af1cac9cd41a7872a00ec1dd8171009215644198457034e144c25b91031c46332c2c2805527e240f458b87e50fbe21145d08e2d0c06204c2e4879b1f75161641983bb2206388c67541a78e7e01245278bb5034e4c6222bc3950ab220cc01d83bb02e2012422b8513096e440c711896c88af29445298a551cfe316c6258845108e1d84753875f0fca1f7c36e88d108ad15660b88049128231f482c4395807605c402484ad02420e542ac85850df235340da83bb14620ddc16c83f68b0b1c7c2c290f117e211343fa87fb0fca35ac3bc4559809204d40b884c90e5e34242ac8b170df2278c8224395895a048401d839512db20cc1dd8a3106ee059c16a8de2872b12b40b880491282403c264872112da43c45f8844d0ff21f946b5839492b71dcc8e148fdaa122f2a45dc4bb0a251b7e41783bb17f60fdc0b6835701c606f41838cdf0f0222ec1f845598e3e523462b87ff11ae43ca0ddcb7d1f25012602481ba8a1b11944ad441380ee40d2089c4271b4a286466c8a4110f61372047c85b08b2228a033c44d0a1901060208019011d01260b884130226012401d8175009200c420980670112044c01d8b17161e33846a88e7f23c239dc0c1911f0b2e03bc07a895f2116298c49a91cd113221f409b91c482eb211440081748827012401d886c82eb24d484540498226019c02481710826112c2ac892d0cee29ec58b8845108e1fdc3fe8175223e1e1c2c1467799c231ec36991c68ab31b7c5298dff249a145c8e384590da6349c7088b1520b9104e0b88067009200ec209808908ca0fd428b8c7f033a0eec5288a5301da03bc6208d51190635fc74e820d0b2e34f42ac8a390d0e37d2209c11308261bdc0b88067009219dc4469080882705c403380490826022464a846507ea1f943ef851718fe066c5288a5301de23f2510c845108e11743fd87e51795264e4a0878c911b342458b8ce118f6351c289851724f2)) (q (ReplayFast.packedGroup 6 0x3b47118579076a026c228830d0fe2211458b90f119c21c3c0c081251a090c3601d8579061a0e5a228c03b1e5d0ed612f80ed02e20ae4017808708ce3c0c64d9019030a365c3dd87a11ece26642c189fb091d0e5e017803b0c7e190c3878745024a36f432a8ae7166d0c3601d857901da00bc18686431d7a17dc5b985a284bf0ae401d839704be44042a1929b211d097e0b8802f0fe2211458a8c4b162e2804055803b091a172431683b50b4e2d748788761010e119c78187130e32083c194825f0cba00821dac171108a2c546258b0f1cfe2c5c50080ab007601b44938f0108ce43c43b0820f0652228c85687130cb6097c0104397857200ec1da84510b822d742d082b9007617045ae8467005e021c1cb817126a6148c64390f117e23a0c45181330f761e743c288128b830ed422885c90b8e0e5c2e0803b0a8215142a18655001e1e043a288890c8e017c35045c1876a11442e4839702e20ae4017803b1c5a1694366806d124e40648328467237631d4291935303f222845f090f30fbe11c63ce8812876b0e5c01d83b4872f0ae41cb845102e200bc01d847116ba021c23385a10e4207bc35945a1805e05c42e08e2d0d9a309c83281690c8d11c60b8802f0b421c840f78471010e119c359c3350ebe2b9c5f885231d061fcc3fc8add025a228c43f8a010f0a18d696c83268b4300ec2d085c1807615042a2920720ce191a228c5c90b8e00ec9b8439782e200bc01d936f0c0215042a2920703de4dfc01d928e857300ec15c839701da388c04e85790b8211445a1910088a300ec2bc802f1682190c387874b1606059a1cbc2b900760e5c9459100872f0ae401d863508a2172465b8cc7072e20b2228c03b26de1d1461384508c6b0ae401d8959076b4dbc3a286550a82180215cc03b005e0ae4711809d0af20c342e08d050c6a1a3432a803b076918d601d8fb68b8300ec776430d82ce06ac0b242b980760ae424685c70b9232dc4ac862d0c6a331c1da85a30d6615142a18693001e1e04186806a891b00ec01786030c0215042a285430c1206ac903906709190ae6381803b0b8232dc4ac82b9072e3fbc5a04397807615d42cd93471c590ae601d87030b82172466385c712b232dc15c8d3d079a0ddc16c82d70f02419c4b342b982d20eec94183ed07d63a5412683970571170601d802f26de180430185410a8a1c2490385c116524dfa381c03b02421c0c3d791010a86431c30090730b9234023d7c703024200ec3d785c9196e25646638ba1105b00ec5a083b50e8a1aca3d7c12100764dbc3a2907308a3114432a47038f5e00bc0b881ef1a562bdc01781710f5e07bc090882d00761c0c2e48cc717420ed47f98b40974300ec2ba859b179d20b64ac882c95ef00bc0b887af03de32dc416c1211a561c0e01d860315ee1c0a3d7c12100761ebc3a5882d1742171c2e48781198e150c6268bcfa0e638b25d0c03b179d256601d8d368f5f05c46e28cf5024200ec4ac8d6508ca131c69e8cb50d9a180c5d08e2d0b9218b431a83790a8215142cf87af0d66003c349806a9acb048401d8171079a34fc49f87031d3a43947938f209a7b00ec23284c7196a32bc366870f1682166c71649599b8a33d4090802f007605c44ac83cd1a7e53b449f8a170b823efc05d4959807611942638cb50d9a3edc69a89589a6f171c2e48cc717bd34ae30482d90076150c1dd90c7253e41cc680ccc71899259e2bb896699eb00ec5ae8cb70076155c0908fb70b52305c2d3800f0a82419c2bb8243240e34049b74ceb8026040265bc03b29dd323603d806f2249315e6ef8512987b35c4081c1030c45302e02a84ad173d2f3e78a936e905b00ec2bb882d16812e6632581e296a313546d244d9877e046401d8e8c8793132c0c1429d94922b744f18ad3176a0f24018806d00ea02040c8895f024a08b4150829d228a13640fe84a704d1033e1e4803b28ba46940674af5a34a065a51ccad718b62b7463d802f007605c422e8b991b0e34c2517c0c70c4111c601d950708e1289601d876b13533f3c7d0489f895a53a45298c8318b6227a28ec51d198d1a963ff871d0d4922b65e78760913f021c22e8c911732334c0c2831717952086230808729d2083c12e81848f934ddc0d994d88f4b101c44f449398b6342217dc9a904c90a56575926a818704cc83e4049a1c2135c575890d05460f7c3e481cf10422d2a01dc295005e0bec0248119018600ec1e69297032e20647d242fb915a0a56061803b079a01240b8829503de424c0b88049052a07bc061803b079a44c40b88049018600c404494451c222c546418ad702661e9417d4295818600c4044804900760a540fc8493026a05f46418ad720661b9649d874c892700ec0618a31079a489c0b38492852b1b940248295026a030c018808900760f3457a81708e93111c25b888e8dcb28e414ac6e50076030c9138c8d00921d2402a803b0186489c0188089079a0a540be812509273dac5174415915608bc2678a25092627545b38e5704ca43045fb429596a205c4024874900aa0a5401d80c30062265c4cc8e11176a39fc58a8e570c6220f43ef8a31232200fc22984150eaa50aa5a8c17100921d2414a803b0186489c1e680310fe232645dd8c0b03ff1fcc02a808902fa265c4ca8999176a33946208e7f1cae460c8c88531099e08bc14d81ff04c9) (ReplayFast.packedGroup 6 0x401c3fd85c88b831b7c6f1459d84be04d46708c7b1ce6060c0c081f9020229bc3af91ef15ae097c0b8803b21e616743fd80470ae104069178d6b020217022e4c1711e461d7a2e0cd6b1176349a2cec25f02e2356c62d86211442031c4c48cea80d3097c0b880690b3a200c09b8d7121a62c5c587808700fa01c44b78c7b1cfe00c418a84631546145c25c90f10c2e228c38b87111bd6168e2008c0e8b3b05c4034825f01a6119c8ae84fd00362b7458b8b3d1181006e043846704be33840558a0118f6334c0c18185041e0c9c092812b00360b9c68c85c11c29034e0b8825f0062118c06990f10ebe32bc3fa87fb15ba0fac8a5445188c62a8c28b842708fe13744438ac11485034e018846302e2097c38e80d3108a214458b8b0f18f639fc28b847f1142228c2138441880238e2069c03108c605c412f87f50ff6034c56e8b17167a1d8442388a30f0a23442c140d384be18740b887fb0fea1c5c38e803108c631ec551851707d61d8436680d287d705c456b8ad518b639fc42388a30f0a0d9a1dcc3210652108c03e84dd194a29121b3c47f0b06234c25583518226226a069c17104be00c4231859b19c2060c0c0807d00e220548368d4d02c64d9483c406984be05c403480d301c70d4412f818901c605c2131cad701d3316c6b840e3818a45742778137100600ec6698ec31a4203a412f87170e1e0f343b088150d9a2b1c57d40c584be05c40628b171ae1031612f80e304c61c5c232813702e2200c01d8ce1015625bc63d8cd31d864934a7285171a4212e418c8a6b194a15c406287a707150c664d98da507fe4e22131c25f03130d9c0b840e388ca097c09b8171100600ec07187110b3a06243b0831910862c5c6708c7b19a63b0c28b80c704c6348468c431982e2097c3df831906a3384458a8d70863304dc7618183018e32320c4c171100603a656b8c5b1115038e9c8839681a701a412f80e901a61c7407140e9877600ec91384eb193206f45dd8cc70681038e1dd8465195e12dc2d140d3877613f48ed803b08a2331c0078b0505ae0d449414069808a01a2048ca6b19b215c43e0804700a6060c679838a808b097c09b8171100600c401d8ee91ae22c5c5858ce112de31ec68d8ec3249a004c048859d0c4e1afc0638a33008a0e2c24387cd01a644a42e140918026011c5198091018a25ec1c589ed19ed01a601d8557160a4a0c0ae81630cc9003612f81710076157400685ab031201a4071871f0ebe2b5c6ad861f0c42200c3ff8125077e064486c809701d245cc6b084f90f6a0c62081c4c510a1038e0348171031200342d5855d04be038c23381031006211458b8b0b161e2c5463d8d1b1cfe312c30f88a30e2e1c44181839987a636ea181caa329d249343b084b908021a5a081c06910c9038e01d817104be02b4a0c818f10060494081884480d3172c0b8825f0aba00342d5818909b2038c233808722ba168489f83bd04be05c42ae85ab09b213f42d080690b923024783877f264d01a627e8171073201a43da83190b12110421f8695268a0b0c494883b01ce22dc2e940e3831200c42318171001a097c01d859b06060fac1dc806301c6003c49385450ba61dfc9a043038c5a0c0c88783b08c5b00ec03487b50632162421986951c3917de1ab824c8b9316ac2ae825f0d361a5460487d70b9224a21dcc3b90b430d5c88743eb873201a43da83190b120fbc1f581e70d2a476416180e70499166e25b8e3709f90c0e074815d1ac10626006825f00760c0c05783cf0312018c071800f05ae456a181c303001a16ac2ae825f02e200ec2d08803026e188c54d8d1b19c22b446698ec303061d7c3b0801300da1c5c36688151c5a34642a0859b017e44622d0c3bb0b96003401d85a1198e057458845cb801a16ac2ae825f00764d4c09a8d1d206516861dd8e9d2506018c071800f05ae0d46699833e860700ec2ab94530b42157400685ab0b3a0eec01d855704be0d447e48e9d05b20b5c1f892830b960c0c03185f68b9305c438e87ff2722187a2d1d1db1461168600685ab0aba097c01d9353026a188454d8d1b19c22b4473981830302502400981f9130e25fc4c58091000a33aa2cec17104be136640181371879040622c8516801b0034080448f8766221a080c17104be00ec30086030b36167436685a309b10036006848f04be05c4043901722ba119c01d86010c061504366933920ca31d43b08c890b921f9456e8ad702621f7c0558a0118b608341938c9108524b62006c48f0062118c006803b015a00c412f81710c0215142cd881b19ce1362006c03b0c0215042a29117091e00c4231817104be02fc00688031dd235c4428807d00e22c5c25f84b91786252c6708c7b143e471c4c28ec309520402006c17104be123c30186cd05b600ec300859d0b3615742d0800c8bef1ec42c445c989fa26b434d934511c624a22d0c25f00764d4c09a87610b422b7456b8ce11ab628bc0c045c190420ef22d1cd0d1ae100360ae800c8b43097c01d9353026a53fc3b08d2f15ba01f467081811ce63462006c357001a002c7838baf0f6a162418c86530d3a0fac2198a9c891f00ec30086030a82151488b86cd0ec22b5c62d825f02e21144401888a88a3003451843b59f2a06021cbc803026e189a15cc2b91bc50c360579452857311cc7e3425f82e200ec01782b904be)))) (q (q (q (ReplayFast.packedGroup 6 0x1b6445490ca866f05c43ef8121006200bc158808708ce00dc73684af11a6233419b8df111e23eaa19bc8cd11ae00dc01780550562048401882310e4e2a7c8668b310336329419b459f805e048400680571c5914ce2ce85330b0710ac01d8e231b7a39d2299c00d0882048401780570ed511061588121006200bc00684eb0fda10ac02c8e23167e03fc69a442b801a00ec21542b1807600344a482b0856b33646f8884b03a21cb41d980ab146d0ac601d800d12b20ad46c887390aea214c5a082b1091a4bd488042b1807617ec15842b592b200ec00682b5216e3e72147c265051a0a3c6f9415f9cae2f448ca412182be0484006803b1f3a252471185791ef10e6e25184a91431057e01d800d213a0486006803b1292057c01b802f0242015401d800d056a1b346c886f70cfa15d42568e311f5a169c529806d124e320c0bd81250c81057e006803b129200ec006895902be1ce47ce8d91216d0d9e09391a082bf057c4ac803b001a0ad46c885fb0aea0ac442942b5801a1daa0afc121005e00dc01d800d0b861b346c886f70cfa15d47d692508243003401d894900760034090815f1b2217e42ba928d1b7a169a0b2c00d174600ec0b24121801a05c4017803700760484231815f1b221bdc2ba84ad0b4e38c40368a5113f60ca416280ff07c20dda0afc00d1b610486006803b12b2170c6c8928d02be419c6638c16806f048401b40cf8e4647a201bc00d0df200ec2c18367056a00dc06780a1120e1d94512403786ce003401d849d02e20ad43ff8031006e021c86a800d0076160c37c89a886cf0d9c15a803708c605c47438583001a1be401d85d286cf160c006803b02e2110448342b58b0600341cd410b8b3e063a063c00d00760ad201bc121018e003401d849d0b92042c30085831b820f0c1b386f904fe3534589836d006e14ca300c1ab0141031e09085830e1e0d9c085800d0df2031c26294e5149a339408b8e8b2815045e006802f03561cfa063c00d0df2160c2e181170076031c2e9c73b2135172e4968aec8b93003401d8c60818f042c09a81710e5e1ffc06345c3801a00ec85d410b801a1be401d89070b061d947d0854102160034512459d807600344a4410b821602742d445838076003437c878e8afb31040cc82088a8b00ec006817108831d0c7d0894121c90fae01d83b9929236c20b2c57902ca34121b3c03b0aae003435786f90ed649442d4869520ad031e0b8884521a62c5c5858ce11a36060431286270026031c0238d18861b2b743af43039aba189212fc09d0afa097a14ec0511b1d097e1828163252907e618283070b1106267c18fb70635038e93c8f1c81a712f469340c596fe3dda00dc2ab1ca9003612f800d01da04647b4817104be00340768119018a34e4711803f01a645b478180871936457421487f10fea1fec80c8d9725b213f400d8f670f0a2cf484b830e81a70314018846302e2003408c8e23007e0484076825f01a621147808851162e2c3c03e8ce1140231ec73f81810a2e04ac25184a9194a2f0c6d289e924f2109c7a883b881a70314018846302e2003408c80ed04be1fd43fd87ff01a61c5c30e81811332320c7088e7f14a62c54551851708a2211c1b387851135034e018817104be1fec3fa80c508c61d7c6578add07d631ec71840c5801a0464076825f1ed2003408c80ed04be05c469c80699c4600ec04e83050776058c74a80458776349492e83ae801b097c0b8800d0fe20314034825f008a1c7c0c44045808a097c0b880690062038c1cc4069801a1fc412f817100d20316a6580450062119c0b8800d0fe2097c1cc808721e2211486987170e222c5c587812b026202ac73f820d041e2284216920a808b00343f8825f02e201140628463108a2c5c5878b1518f639fc62580d322a207e487888a30e2e1c4418141f98076206c01d8545001645e43e9860081a7003401d8045077e2a641b990d9074e0642062c04500760c32022c00d0fe2097c0b8804508c621144288b17161e2c544b78c7b1cfe312c28b847f01a6031409b83151dd201f403887611146185c46a85a281a7097c38f94090b39031623f8171001a1fc44228b0f1cfe097c069808722ba16e422088a2808b097c022871f03f1011603480c5008901a61dd800d00760ddc1b98f2d1e9e28c416a82d907420e9c1aa8cc71ce21e041f887ad086a01aa006c25f001a1c7c01d806902e2170c01883d320662b7456b8ad50156316c73f85c908ce43c46488e8322ba2fc445188030fea1e1406785831a62330c505829d1656123e7eb848e8b93170c03483d3007602bc0cb45c384be003438f806902e2170c8198465195e2b5c56a84c518b639fc36890f11472324484b8bf10fea1e142c145c3801a097c0b885c308c6263c03490a48b8701a401d80ad28a500360348399001a01a412f81710a12170c40190f1108a1c5c3888b17161e2c5463d8e7f18960c0c84b45c382e201a400684650076097c1df81570b3606446bd835721b1003601d8069001a02b4800881a80d3097c01d806926a604d42e48ae70b85172601d806926a617240b8825f20662b5c6ad8add19c207e41e681351ed2321c7398cd30026346406386251006489c64c8bbb16451726034803b26a6170e01881f982e2097c09a8f690ebe07e456e8ad718f616746ad8c5b0202193c22e8a850b86) (ReplayFast.packedGroup 6 0x293c5268a53176a33946348c3918b620fc66887e502ca1b346c886f10cfa0944397814516b62bac15091a9260243bc73780db003a094c4bc416582e2015c086802f098e118c01b84ad0a1e294c62d8cd114a239fc5268ce5128200ec00683a3028a2bac8c8410d80d2033e01d80af0232514a034c06902ca118c0864069801a01a4067853e82cb00dc017805702e212b428b80e914a504360068069019e1d0c01d844708ca1abc2ab8229044e1dac339941e80d3015c0b8806901ab118c1be4069806e00bc02b81ab0076003403480ed1c4632b404e846525f21e32034c17100ae01a400686f7035600ec7168e93018f11941be406980ae06ac06a80c680af003401d8057093a0034034803b00ae24b452e40ff82324482034c03701fe04342568e3114a227ec231806900ae00ec00681191996427c5c78891105e01a41df81190076064403690d9064e0d5c8d6410d80d21b4207fc86500d3015c01d800d00d21274067c00d005e00dc02a8e73132e2ed461a8c8314a6384458a867502e200bc01b84ad1cae040460a845d24562d2c25d88b51446330c422406980ae003401d8069126a4b32034c00d00ae1d0c01d80690dee172a034c0cf08ca05c401b84ad0a2e294c62d884502e200bc01b80cf113e01a43f880ff02e200bc01b80cf08ca12b428b8a5318b6320c669812503020c5c51040ff80ae2c146f140cf806e003402b874309fa00ec357878d125a1dac25686cd1b2207a470e839305825014076907b07da0fbc07f847705ad015e067800d00ae1bdc01d8119077e180c71691571ee5033e017810d019d0486711809d175904360b887ff006e3bfc73940cf801a015c37b803b019e36ec2ce876b1f4243940c5803b001a1dac96f8fa0819f015c0b880cf005e1ffc0908f0300d20432090c05702e20c3c0678465005e048428b849314a50486076846502e200dc01780570ffe0434043885121a6130c09883171765043600686f70c0600bc1dd85a106e5033e02b800d0dee00ec357876b1d261e340b8830f0a8a0434a664057805e05c43ff803700ae04641df90211b761cbc06784c9095a11947ba4117914e4642067c3bf023200ec57a929680af015c06740db90f63c3202bc057006200bc397803700aa04d40b883f91ce61f943ef8997132a38445da8ce51a362c540dc9509179633645418295099e13546d284af033a395c17d40cf805e05c43ff8037018e03544368467010e34247818e6d21a62c5c5858b0f01ea03bc0988a01187239fc6528bc3064e42b442589f514ae033a06ac037005e05c43ff84ad08ca145c5298c8318b6334c22e95090c622f2c18b8da6818f00340b88993006102ce64c8bbb07760d0419e80a905aa30c202bc03700aa00bc09a84c9264100be01d800d0242015c017893b259a045c063402f82e20ac40908037005e00c402b816b010e119c006803b1cda02cc49a92cd00aa04cc5838997133238445da8c4113f62c541d983291f4e20fc66887891796444455282590462099a059c057005e06ac059828f01aa0594711848c81ab003401d8057005e06ac966876702e2171c2fa80da816700340908057005e06ac5d1803b259a00c4158808708ce00dc0b88e6d02d610ac2c192c7051e1b346c886f10cfa15d49538fbd0c7e02cc59f85ab0b8e00441bb83750a360d141b1847d09360f040e5835b05e20bac176832b0fca1f7c66c8d0301aa212a195c1710562048401b802f0062015c0b58087107e398c58b8b0919c20c5c0bd40d5856205c401781210062119c0438057006e05ac17887e50fbe3ff4732885b095e0674077823301aa414c55342f1864e43dc1c5428f801a0faa02bc057001a1bdc01d8121127640ea063c00d0dee048449d828e80af0034063873f1066160c006803b024224d4966873f005e015c147c59d0ed1031e006803b066e1ce46c890b1056200ec00683371292031c387844102420ef40b88031005e021c01b828f082a0bc42998e231b7a00fc2bc805b0c86358470a85ab068a12dc4ce856d0a861fe443d832b107d15b63f9950d114e38f22a1c037024200c401782b108ce021c2e48bf71cda2a944fa8055179642ac42b83292a1627fc4e88999138209948548b0685e30484018802f006e05c41588467010e11042e48e6d082a2a9401d800d1292031c1de84af161250f443f81cf0a66388c6de803f0af2016c3218d610b560d144ce8bf7040e26fc4dc8c5b13fa2604a86832905e242aa299c03b001a427419b4415851e0ac401d800d066e2524063870f006e00bc220805502420ef4018808708ce08c436c88a902be129c20a8e231b7a15e402d86431ac216ac1a28a9f133a26e481644158076003484e428f856200ec00683371292031c7ce85410e7236443878121006200bc01b817108ce021c22085c900aa0ef473687e50fbe17f471685ab0c66388c01f805b1ac20d1414787f920d22f2c6818185109609644ca8231153d0cde220803b001a14cc30485431292031c2cf8e23262e18ea147c171005e0ac40908031010e00dc4ce84670b920154736803b0fbe0cdc20a85c31be22a94514884b17ee27d45e58a67194a15b42e985f913a22d8414745f9824200c415884671cfe2ad417889a48ba70484018802f0562021c2338037160e43144cc88d12a1517261d98ced2159170e11887271cae)) (q (ReplayFast.packedGroup 6 0x21246938e11162a211c42287e71a1d07d6006851510a2294c6418c5b1d5e07d21d3c00d01f219dc6eb8c97162e01fc42388450fce418a15ec0b5057a1bec08e8317801a0224232839329ca353c528819915e10af600687e9074e211a0b7c0b502ca0fbc1f584b7098e1d0c0b780891dd105be18b82c107822df406f824502de3fdc15e43ef801a03e469c43eb87d6059405a8d71162e31eca72825887d702d40b28d71162e31ec60a8165016a35c41d3cb1718f6539408e880d226a25041788fd5074709147fb439f90e2287a178c6eb082e0bc408e924b101a06d461b40b5816a3ca21ccc6fb0ed90e4e0448d5e8673488c19bcb9106e60ddc3c087d924e50c5e0f4935685f7131c1bd83391906294c03340b587a20c5c05a828f001a12b40b284c714fa325c09b8e9d06610ace20b82b317ce2e8c18593831fee412c6dc91d70ece4e2a05ac0b50566105c1e882fb066d0d865068a11186a2d8c1ad435f801a14b42958dac8673003409b881125e20dec4cb89951332320c61a8c691a3630e46a88a53071e143c7a4833906b60d7c2b092770bb2188a1afc00d05fe2584a26435b801a37bc373935d1212225c46d4339801a204497885630c460ce46f785d90b250ce62eb800c862f003405a80f9082e0c5c1e88337823a1bd44068fa116fa30dc7c9926304e6206415d432b801a17742ef8dee862f003407c82fb05650c2e5d193831b724282159c2cd1fee0bc40f38b7d0b7a532415942fb87a223cc7fb42f1859a0fc420b8b7d1f210b361228417056309b41e040b5801a059415880f101ee03e416684b701690b36006808908ca03d4a728a4d14a2294c61c8c411aa2320c106820f1d5e478465289b3134e2f9c815893103621a641f190fe8563119404481651bd2131c147429588623a7423c40b587a202d4147c93117cd02d600680f701e2119404484c7016a53945d18a5114a63104641820d0306072c42f42598df60472128cdfb214107567d082be83a724dc37d939311d5062e37d827e80d70eec16a82d700d6349483d925880d7337c69283bb05b20b5c83d9283075e20bc30483571a0e01ac41a4171a9da0eec0b8928306e60ddc1ab8adf1ec905c61dd907b05ae36741b68bbb073e0cf20b2c02f160a0eec692837306ee3d3c1ab835507420e9c16c82d707e21e04035c00f0f5a07c4185833900d500be1dd8e9d005d015e1dd8f8a80ab03d41dd8055024a04ac0988e1500ae12dc2884121913a23244844119801a16bc4538ab681df0034402861d0c364ad4295859080af00345278a5317aa517c5778b6c80ab003407a8055094a015c261887f021603dc0778ab9100a229c086cb631211042e067817c81df00345e580f11d46158c07740f5801a14b45f08dd50b3103be006877903a608344df89c11ab6360459d85910bb614ac31087232085015e0068055094a35ac6d289e701de1de4720805701ee0b32077c0ef001901560068055098614445278c3511be23840588ff080ab00348fd805516b2158c0558c7b041a37d428840ef900a23e202bc00d0a5a2f8442b87911665015602a8056819f00344cb899917aa31045b681d51f69030616c879880d315540064057801a015c0be8997132a26645ea8d1b1aa22db42eb862280af003402b859114e629c461a8d1b23f617743114057801a176c2f186231bde30d454a40558b2e29ec6c08c7b1672144448088a080772c14017803787762dd416c93c106d900be69283bb23b61cca006c069001a00bc49d8c24805f01a401d802f02320f4c94b819710324362017c05702e200dc0348031005e200c09b808721a500de06080f501de033c02b802f006e05c402a8d3881eb003401d8d910d46388c2fd809d216503be017805700d20e6409b8171001a00ec0608d910d460f340188037100634e486980f501de01b408587b917be3efc2bd835e821701a41cc803100de2f0c5038171005e015c6b88b0f1cfe2c5c4b78137001a00ec96689351006042c55983610f4e13346d9410b82e200bc02b8d711616346c034803109b20e5c35f8c8c8183033c02b80c100d200ec006817103de24d4090800d00d224d401d9120818300ec0068949018103fe44e887d27110306006802f00761dac39e8fa10a823de47168f990afe388a034c03b001a0594060892d00d21bdc07f40c1821a05c40b28057005e200c006810b1b2219f40608145098a45445268a5114a633946348e7f18b609641c7883f19a20bb43f2939a818300340858d910cfa00dc256810d08c605c402b802f100638c45288a53188227ec62d883f19a21f941288c85031601b47d3905b22221de4060820483170034034803b02163644351811903150946006806902161bc401d82511b221a8c056941f25dd042e01b84ad02e204340b2806900ae00bc401811902160514262915118ae29345288a5319ca31a473f8c5b04b20e3c41f8cd105da1f943bc8a0908ae00bc02b8145006e43848d1835282170594034803b001a1d0c3b5909f021638b212cc03700ae00bc11887252815062e9b5818e82cb015c0b8802f006e131c086816503161cbc0a29151149a33946348c3915d6468c8708e511c961f2c43b88b2831700340b286f700d200ec1d181191c5a151484f876b021705440854165821a118c0b88057098e00bc4018037001a00ec25689410a1e) (ReplayFast.packedGroup 6 0x49425b817507e634ec3f8885b025604c426184bd095a1bb40768faf04d606945e18ca512be27d44e482fd0482193c6fe805516a608cca2640cf801a130c25e84ad02ea03b43768f3d02fa265c4ca899919c22ed461a8e7f1f5e09ac06783a30352287c50c89b513de077c17e9269067a08d20d4c00d095a1bb479e81a88747003437684ad176a09ac61a800103523fb432692ac8353003425686ed18a606a420387e31bfa4752067c00d1332354462086ed23063924a3b80ce8467158443d8ab48183003403f8073018212b43768f3d0a22293c5268a51176a2f5461a8c391cfe3ebc135823325e22e543f193010e464eb477b4233901620143bc895f046646421b0cc391ec249a219ec80b0ac21ea211ac00d0dda37bc3f1944d1796349c455823526b22372185c3d1250635ec23983571f8d0bee17d8fa116fa028c11442fb857e035c7e340c1801a12b4376808908ca14445278a5114a62ed45ea8d5119061d54724817d026204ac98e8fb4804f009c49b80c10e860e62060c0270df624dc0ba80ed0182131c1c982fa86131a7432340c182ea009c1e382dd1a4a030217dcec9059f1bec7d08b7d036e09b41d193f4856300342d687231ba503061e386fb126e3d2c47788eb060a075c79c88c31379009e013828e80d3111c8504027804e05d407684c7072601a403680c1066206ee5be8b7e818300340348027098e05d407688110562030425284ab03761fac3f188cd01b624244cf8b66837700342638811026e4bc40398b95133e2a42077c85917c2236444e88a701b50306006817501da0ac4084881100da131c1c98f3d018219343918b7d2186111c70040c1801a05d40768073098e204409b92f1056203bc79e83931e96030422381ba818300343f184c7102204dc978850f149a294468d8e7f1fa2003445e80c081df015422680ee856300342638811026e4bc403f80730daa1b9c32888bd12be0bec16784a5095604845af8b6317aa356c15842fb801a1b9c36a87eb0fc6232c6f88bc712124c9431142cf898e204497882cf0a1e019c7a483611a4e0d1c1c642cf801a293c5268bd51a360ac62f6858d0c4509d65be8e5504e20ac2034c069004d07c65d18db1292e09d49d0406982ea03b4263839302363d2c01f81e500d22e8c18590670343475c7fb4069801a131c0ba80ed026e20441bd82fb00d2265c4ca84a509562f5461c81211c8e2e543f188cd01b62422090c00d0daa1b9c46786511cbe2422013c175078e009c41184fd23b63d2a086c00d0abe26d45e181df0a5e1072085c5d70c4103be0068b9500aa2a4426192e881832f1c31140698abe1ca46e84055801a37bc7278b94804f00341e3817502363d2c084907b007e0c141ac81f11a4a0fcc16a8e9515b20cf403680a31b7201a402c805d088e3e8415d822b0ba2195433e836f001a03d425b80ed068a0e9406086490f021e6c3db8879021a01543f1944d19b227ac16780ef02fa04ac4af852f1bb6212c42c81a1004d03be4cc8c831cfe294c44e88d30a21015600680f5021a01540858b95094a2a1c5458c391aa239fc0778120821b003436a86e71096340c66c8805157204320f8c305078e476c1d78b752586028c0349307018105d600680b5006202240b28175061211744df8ad70ec21d7c36786db298e06640f88207083e1a0c703805129e64782184c00d016a00c40448175061203e4371926686130034a6f8ffb15ba02ac184803082eb003405a803102ca0fac07c84411cee384458a8174888302d40f643eb82ca02d40f6845d137e00c40448309871247e20f6c3db127a34fa05ac00d02ca02d41f5845d15ae4f540b280b507d6117459c8ad714a607b422042ad826e39420f8c089041d07b600687610ebe1b3436786db03da228c450837d08022cbc37741ed888e1194836902904fe35340f88f93061247ac347869103da0ab4222448d83ea228c25c85a28883059405a844107d511760068c8318b6342c75787e71d611106006841508ba112c53d8add162e1b3c36d875f1ae2211c90185e10cfe163a1f5c00d016a1104371816507d61d8456e8ce118f64934424445d882a3b5a22bc20f041a115c7cd81e300a2164222bc20f041a3e6c343859088830fac05a81650882131c25f84b9001a0f4412c876115ba33847578a1f095624ac19c4441801a059405a844107260fac1e8825920321d84036807300fe2b746708c7b1d5e3b0c0c08515249a28f40928447143a11647b78b91096a53741b9847d27fa0fc42de8bfd1e3e47ac347904903da41b2220c00d016a0fac0b282590ec22b74670896f18f63abc8f08515249a27d451e8a1d08b212d4240844102f22f12220c3d1172202d40b282590ec22b746708183026e1754215c3d110990fae05a8165082a0faa1fac46526150fae56e82bd8ec209661e8899a82df00344ca8d1b132e2f543bc85af101217b42f786230cfe4fda05ac00d016a05940b782bd097e12e412c83f509520faa1fac00d01f219dc58b8847108a1f9c6878d2707e611641988c7e84b3059415e84b9097e10ac37d8259011235340cc8a350b460fd2215c00d02ca0af425c84bf016a1fa44238b1719c210ac2558eaf143d10ae05a8165057a131c25b8c9505e30b347fb82f0882b003463d8ce11d5e471a15ec00d016a059415e83a70952128c0fa844d07d7))) (q (q (ReplayFast.packedGroup 6 0x3bfc37147478e0a1fc42638ed90e8e294c6418c5b030a060481c9509108604a4097849317962f0c03d86af1b6249442ba8c068f0b116425485168e0b2e8c3c2892d0a3a0a1425b94e514a6320c0c081250e0a191a3c2cba31002131c76c874714a6320c62d8185030240e4a848843024a04a409784930c8e2f2c2ba8bc3180e01ec3bfc6af1b610a1635782848e8f539428a86af1b62111c41b8c068a3b24b417e435d844a1bbc07c83bb0c5e1ccc124806b0a3a0cfa124c3bb19be0c1418383a10b9a1e041b787d117820b5c1f8800f04920d72317c3bb096e18bc69247338776476c384806b0df91c261dd870d0e120b54a438cc68e130c1c1dd870d0e662f0416a8e9d081e0dbc1ab8e288b9b0eec38442258dde03e41128f71173e320c70884a90946294c58a922f07f3349c14ec845108e124c68742258dde03e42e68e73190638445298b15053a24b439e822507f11cf61dd84b717f63b64a72873985aa0e742ac43f987760fe41d88e15037a341c1aa816d198e19dc73880631d2a2e441f88dd90f010fe61dd8cdf060e1c3444a82d5116e3a741b7878106ae21ac714429d9ce6384458a89951872346c67284c907f21ffc730926d2a12124c22090c10539173637780f907761734304883305b2132476c833f0e130e848ff45cd877603e42e6892d05fa12dc5fd862f9db218ae16a833f073b0eec1ce836e8b9b03e42648ed909921c241dd80f90e7218bc66f830707520e7428191ff09320dbc3c087dd05ae1734315863a8e7313241dd8447086214542818a5306aa320c7788d61065a0dba384c3bb01f2440c3848733037a3d9419d473387760c1c3868b6f19711c3666f83bb07e21c1c7e447098776111c28a8a5319063bc469d8e151af60b5420783571a0e38a474e470787760fc469d835501ae0dbc16b81228e0b15d44a493e485fb1cfc17e46ef92761bbc84546bd90061af4761470392762e8c6b946a18aea1a8237ec1bd1eb51bbe37786e48df33d7416a83c306de0e741d280b28def0f0c2908bbb06aa0dbc16b832d1e76048a378c13501f205f44ca89991a3631040dc854120591bbe0f786ee85fb24944a482fd0aea4f92377c93b09ed0036645800c8ddb417c00646eb94ea0032374cfaf00191b9e558800c8dc72594006454d8a9a0032370ca1d00191b7e60f800c8db7365400646d99d46003236bcfed00191b1e363800c8dab3abc00646d19e6a003217ac2f500191b3ea58800c8d7f2544006448b891600322dfc5bf0019116e22d800c8d67248c006469b9c12003234bc747001919ee33d800c863b0c74006436586ca00322a8c55100191a5637e800c8cef372c006434b8696003205bc0b7001919d6770800c8ccb3c2c006465d8e0a003232dd4930019190e50d800c8c834bf400645678ace003231fc809001918ee777800c8c6733fc006428b8516003222ac455001918c670b800c8c5b21bc006461d9d7e003230dd4c70019185ea50800c87570eac00646039ff600322fecd4f001917ee723800c8bf3472c00645f5917e00322f9d1fb001917c6a26800c8bdf508400645ed909200322f5d3ef001917a65ca800c8bcf3f7400645e59f6a00322f1ce3f0019178679e800c8bbf404c00645d18ba20032091c1230019177677d800c8bb7396c00645cf8b9e00322ecc70d0019175e62a800c8ba72db400645cb9c8600322e3cdbf0019170e6d7800c8b6f2a4c00640b1816200322dace41001916ce6e7800c8b63176c00645af8bca003207cc0f9001916b62f0800c8b47179c00645a18bba00322cfc5e300191676374800c8b231b9c006452b8a5600322c1c6db001915fe2ec800c8af7177c006456d8b5a00322adc6d70019155636a800c8a8b1b3c00640f381e600322a1c5b5001915062d8800c81e303c400645378a6e0032296c52d001914fe2d9800c8a7316dc00645338b5e003207dc0fb001914be29c800c81ef03dc006451b8a5e0032266c6e100191276371800c89271f9c00644458fc60032220c7e1001910762f8800c87eb17a400643eb8bd600321d1c5ed00190e7e2f9800c867b1bb400642fd970e003217dc5ef001909065fa800c846b156c00642338fd600320efc7e9001905de383800c804f009c794410b801a0f445ba91ff06ae0e840bb92c2819f1c8c93d4055801a157c394810a804f009c1e88055051e00340ba80ed095a0fd426380cf14fa01b40d4c331034b0b54239834280ab3be402a810d9262336a02ac027095a05d407680cf097a130c02a810d13a62ed46418a4f0302145c0958f49073d0436006807f00e605d407680cf098612f425683f50dda09ac0868181132e26546418bd51a36294c28b8f4928861c8c7f6410d898612f409581a5073d0156006817501da009c06784b7095a0fd437683d100aa06142238997176a3ebc135819904560bea067c00d095a0fd43768a7d182a325c039807f149e2934529812b176a30e4641919712be1bf413589c9289a202c43d914912121c8c455824080ab003426184bd096e12b40ba80ed0dda3cf40678125026204ac0d48a1f1a4e28641f48bc313de280c00882fd069a048c1ab8d7b0fe201544e989d7067a517a02ac00d13961bb45e1852f0d8e2a541358755048204342d6872300aa187c2b0944c8353003425686ed10b606944e889d51cfe2d5ca3641a5801a) (ReplayFast.packedGroup 6 0x19c419080c9019a1e445998b3d176a2f5463d826705f60fac3c286db0cc206ba3c8c01502de118c450478988c61e444508b3918b61b9c3c488448f231e4437687888f2321148798b170d0231ec2284789902611043e28789108d1c2624e8f9487bb06146cb8f0113323844249844113f62c5456588128703118c24e80f91a1a1b9c42388450882204c3d0838100fa1d8456e8a0118f60c8428b922f18050e060c2923d159505be07c80150122127438440918032005407c892d07ba1ea423187ad07023fe40438791026e3b0c4ca899918d227ec7d387af0fe231bc18a87831c4a03e476189951a3604dc25484a31b4a349c66c816f0a6618fc311867f01211ebe07c8015003224b41ee87a90f5a0e0467747918e8624b43c8438188c634e4142808719363c0c1c08de88f5b00543d483dd01f213149878f708c0f252430347a9802a0f742ed90848f232de43518b708bb700c4043846701f205ac0c289991c2231044fd8b151082161624984410a3b444410743dd8032147441183dc8a3b176c00c892d002a1474399874309fa16143578be3180e07a470e8383280a50441f684768b0b118c07c808719363c0c95f8de91b2e1e843fa84a90946108c2c247339ce6320c7088a53162a2a8c3c2922f0dce211425d8cc31b4914762ed801508c6006449680f90e7e147425b8de900da2e0c4aa93e48bb7006449694c28a3b20cc28e4019802a03e400c85db093a53540188703898e536a2edc0150032176c07c8463195a131c5518a5318b6383406e45db803206ac07c87031d86384458a8d092109006600a80f9003212742ed873308c61e4477c871d0eba1bac6588add00fa01c42618ce11766364c0c0479188c6127474c47598e4213246584733802a006424e80f90e13535401845db893a03e4a6a803108c6068438481850756060403887330a2e293c5298bb517aa316c13585db0dce250c422473381f21274a6a80310e12061403881810756118c25484a30e662ecc6d28bc3019a1d6483484930dce1e2654782fa8eb321148798851161a2c3c481923317aa39fc8ba83ea8e67130ca6d4709990638445298ad7162a2a8c3ae89051089006600c8705926e422237ec9370eb11bbe1e591b28033005407c801908c6068437786fd1a121ffc58b88511e02338463d84bd098601f403881810f0a4c2237ec6af002a118c07c81690efe301c4aa8d8b24191bbe07c92bf0952128c23180871e0637a46cb87f90fe6130c2c2c4931b11068623184c9046e2a8c6f4885109261104529807d0ff2320c2c28bca803303e4018893b061e119c0438f03193606146cb87f10ff21fcc17383bd1332124c5578a65193231044fd89ef13ca0ca4162836f06ee0d5c68381231c16004442a86db1d82542a00ac0f9002a006437e849d034252f47ca8ec283832ecc8e341a18dfa127400c80f9122a005400c86ef0dfa0f4424e84c723e22ca407c94d30052419c0e0881d0baa487c16c91bf1ebe06820e0c0150382213237ec0151e511bbe00a947c803300541e386ef05ba1c14a6880191a4a1bf200cc92b0de2127438e875d15ba31ec4f18ce115a62f545da83c701f204d42648e6102fa468c021806d17fe12a47b68a33002200641f585ab0e662dd43844733972247fc1ab81228e1324ac1e382dd0e123cc4281849509323f243ee81230f02035c1838de68e130f1c69d870d1e2206f46838355248205b237ec6fd1a4a4a0c386907b05ae4c42382c01519b60054378849d0dde0f1c666871d0eba2b7467082dd1ce634945e686fd96ea173416c93108de324dc84346ef802a3d1a361c49d176a1d5407c826f22661c74361817d0c4a01bc101856d215a1fba361c0f9093a2ed4135813102562f0c4a9894b1796271c52d887b0a7a351424486c6870b12743aa80f904d6150409886150fde254c43e89c723ee3512112c71d093a03e43b08ad317aa0bec2a0864115ba338456890190302334c0fe91bd0c1e509a00ac225093a00543778cb3070a124c37880f9093a18bc92687850a2612e46938d0f108a43cc5868b17176a3384135818101921b0a1c2c0f9093a18bc7ca8185030204a40978c93238e144c5e1838500320032377c0f9093a18bc37e84930e0a12fc377470581f2127431784a30952349c68793d68dfb03e424e862f1f2a06140c08129025e1bf492684bf149e47c45ea8a3300320e7a37ecbb3178600649b3839e8de303e424e8fc28ddf113465a462f806240643b0807b00de2b7456b8ce118b60604094835d92be0a7200ac225093a03e41ae801529a60eec317873307df09241b3c06b067d0056112849d002a1c7c6968e72802b0d7411283bb002a20cc1b3855707de1ce45fd43ef8776440c38481bd001e0b5c37e43678776127407c91f10ec212dc56e910319c21c247788e14802b127407c872121d6132465886eb15a62b748f8844d176a2f544f18c7b24ae0d9c2898a331766005400c8a8304ce0e7c1f58231088217121aec225093a03e4018830f07861d8456e8ad715a2424c6708d5b18721c8483086f90a3e111c5dd847d06ba04d43ff926d0372122c378854100f6257c5a58a6f07be47421aec3c30df2147c5dd835523fe18241e1851f22062eec3848c98844b03e4377822506ba0fbc38287f10e8e24b414284650f123c5c3c6d24d0f0a145425c8da48f13)) (q (ReplayFast.packedGroup 6 0x12ec26084c9096e26646418e111cfe294c56b8b1503861c7c3ae85a3108d08560b780c9002a0c340c08185024a04d403682150cf21454551857d088e11f42818439887219ea281c3bb0c1217341a0443987760ad421c85028cf304740b7830d030206140368135024a005452a8c4b281219e4a7c867b023e179e3b085450bcd19ee1dd835d0e72378a33cca55189650245298c5b0e4243ac33086cf0a8a2a922bed22f0a2a144c22c8c0e842b032408e830d030204d400a84b70992130425d94f9056a118c08f83ab0ad6132c10a8847108a071c3d0879d0a4a29444fd8e7f0642101444d4525a4560ff41dc4215962a343462585450b0608521dcc4630386211c4228b3d038e28043d08320861b04740648015132a320c6728a5315ae48bc18685151546144c22c8c0f090639f439e835d026a355a1aec83305690c3608e80c91906294c9178e11162a266473f8015096e132425d8f69038509d61dd8275255e30ca13ac82f0b81070e41982b508c61b9c28b8845108e303c200844108e2226a0b7c11d0192005423281c301e203dc0b78cb529ca1b342a2858314a217f4449857c82df03c4076816f02f20a640d6830c82df12ec26084b702de11949dd827503060eec8f68b91143e20bc15a871f20662f2456a840129010ad61dd896c838705bc23293bb1ed20ad4419904f1de2378c1f9856b196a32bc2a2858321c505be2328999190631045298ad729ca393428b875f28121d8425d8715052e160c552820907fe287a08ec1c3002a1bec064835d02de1abc3bf8be31a7203b406a811c82df00541ae81c30df603240b780f112922f8c26394e514a6320c62d86610db247b4627416f802a0d740e180c902de294c6418ec3030a41540438747125905be064801506ba070c37d94e5098e24b40b7435d8386005437d80c903de24b41dc826d898a53945298c8318b63dc4a2286a701e201bc1ae401b9f4209b40db801a8387005437d80c90a4a070c49686fd0df209d41dcc6af0ed240bc0db939911d509d62318087030641f4640899919063844249844113f6294c58a8acb22462a8c7268cd907fa48a20e1c5250192118c00a86fb0342070c3bf8d090b362c5c6708ef301da0614036934b04e9070e00a80c90a4a068423186fb0772021c3ff8d091e022c5c0e185fc8343118c26481a1154608dc42880f714a6124c22087f919062f2c36c84cb29ed149600a86fb0cf624b437e85250cf21abc2fe8769036e40ba33cc67b002a1bf437d892d0df21a940c1867907762fec16a839d23351bf649686fb02dd149633d892d002a1bec06486f90302320c3528a530d5e155c3b4873b205e323c67181b7060a111c7fb8e550a2a017c1dd85248df304d49d846a5819219ec49680150df6320c52994e5096e19e61dd8c331e863c9c47788eb060a027433c919304f60cfc16c8369105e0ec233dc0150d4a0d9c00a80f701e203b437d80c909920f2435785570cf617f413f81b704562bfc09a872f19d20a8451989df008e356ca1d43c9899253945298c8318b619848f683c88cc3542433046a58d4a00541b346dbaa12071c42143b98df60ee21b3c3bb18660c1404e83668d4b005437d80c909923b6433986af0cf6060409a8aff0ca63edc647467b8d5e13244ca8c8319ca294c28a84470452089c0db81cb1cc22bfa339c4c908ca53946f48a5300f6320c62d81812a12132c330c847038f124c2208bca82df1d0c57640c981924212010c02106510326064816f0062021c23381c720ca0ed407685a3108e21a430d43b5810e119c78181851b2e1fdc4cc8493188227ec28e41c782de03240188087002a3ba485a416f89ee005406483b502de148c018860101da0f341c4851f177611bc122827912ee19cc79381c68c032004018862f0a8a160c300895710961c64878463588821de2300c8011906384456b8b150ebe40e4a8488432466124c5e545e78b06212a291c1ef09ef24bc27b43b58192005485a893b09ee180484540c9819200541da83dd08a3088c49c86ee87bb00c40438467061e148c80b88a31142215443c83dd125e13b44198d990e8a3a2447743dd8062119c0438523114239f4390833510f621fc4808add17e21fcc92b8a01092618d215ac087202e119c8b68f032032365c1ee81cd03a21fe43f985450b06124c6c782b4876b00c40648087002a42d449d86fd061e33a47088b151a12530a064c6e5019205be11194de81930054372830f003203b404890111cfa2b5c6ad81b90af61a92048c3c318521be44b64019a02200c4372830f1ed20f0c73e8add19c206147788f6b18660c148cd4015802a024424e816f00320e0476b4019803203240d7c92b1f0d03260b7801501920e0458b86e7108a2aec0d7438188c603e46708c7b0cf61e320d7c46301f21fdc8768cd92046311c3c640c9802a02440b7849d0032032437681af1a1a32420d7c49d01f206bc03e80710702284c5e5884508822c345ea85e687032f0c09583b4835f1ccc231849d01f206143758f01132e266464187170c221c446618bd51cfe294c22883eb27d2212a064c091093a2e7407c80150032024424e816f0702118c3c487770ee603244228851162e2c3c63d8e7f0a2e1e1425181130f21032607c80150032024424e816f0702118c1ee807d00e21c240c087890eee1dcca6a87a10f3a) (q (ReplayFast.packedGroup 6 0x118c5518a5314aa320c62585f90a4a17344258717195d0ade00a811d0872062449580c902de0f447b7825924460cdc752924b23e23d2c16c8557043a0cfc0308274848f0474a5e8189819205bc08e80150356131c21c8189026e204438e82b708c62a8c7be8cad149a168412342b784b231ac8024189823a05bc06e8188843b1c040db82b68313047400a816f035610e406484c707a20964678884d23e22bcc40e88170aae0adc0c4821d237d14962c187608a07419c1608e9f241110e637d89371ef5088625b84c923b505be08e8bdd1cba0474110816f019210e42318ef90e3a32ba21cc015023a42645ee8cc718660c1419f82d91c750ea67fb85bc844304740d7811d1df2005484c816f01921c745bb8add075231ec11043a9802a03240b7811d1df212f42618b7715aa39fc28590a28633021c107404597ba331c619830502c6476c02280368443145c5e4844708c63f1a0e1d0ad0ca105be382811d819200540b7822103862c5c67089e312de31ec926811d29ca14545518513088e11642ab8c0f0902120c15683a902660a6c7b894450d4e010c0788a32823b032408e816f03862c5c63d8b1518962c3c73f80ab19c2088400a84b7098a12e418c8503096a471c28584b5147a10e218cc4b9098a493423286e30ebe145c18c8da50d060ffc10441c3844205bc08e80c9002a08a40e185250c12295462584b507721d2c12f850305524e0c5ae92a48c130054064811d02de08a40e185250442493428a8aa30a2635c422384590aae303c24186090753097c1d485028c1304cc1dc8add19c2278c7b894450536010c36c43b9a8121d7c3b0871507711496302846529ca47c46578a510a8a160c6208e7f154a1a0c3408209041a227403d84070361070e110816f023a032400a84b7098a070c6b885038bfe249c12f82b71d122d7415ac1e91ca9097e3a581b31fa5070e25c84bf098a08a4566846503862f2428b8a5114a629546208e7f1906312c37184b50ec236942a287370d061a043d282088387119425c84bf098a08a460783ff0802070c25a8c7115ba01bc67086d91d8508a642384931d61070e4da8acd03862b7456a80ab1cfe08249c486891139070e3af87610a8a1cdc34186810385088608e830d002a05bc0d580c9023a131c0ec924d0a49076618694e482df047400a816f04be13f415a822103b2294c52a8c5b0c11076600a80c9023a05bc12f82b504522d740ec422989fa08841148b17162a31ec62584b5147a291c31a84630a2e11fc281463596ba155c5bf875f0ec21c3c36680c51e1e3fda114c4fd044208a452a8609989612d42f3c8470926284c42245cd8a8a37e225ac75f0ec21c4438b83b98b062a9215ac25f02de0474064801507720ad2238c8a32712101c50f4439a10612d21dccb17161e2c5463d8e7f1896173215ac25f087205bc08e80c9056a021c1d586e7108e21140c18185088203c42d186711d0a334c2384367884e228215ac01502de0d9a12fc01502de047406483b9056a097c58b8c7b24f2149628a8aa30a26111c22c8557181e11f45ae85bc84bf0ad400a80c9023a05bc1dc825f1a122a8c8f98a551896473c15bcecf1a9a249c7a58b5d2629097e2ab825f1a4a11cc15b42b5802a05bc064811d0772251c25b82b514a2294c52a8e7f18b6312c12f8b7708c605a490688451d12240476588ee856b032426184bd096e005408e816f077214945878b151cfe312c15a84632146145a15acb7705690fbe1dd83ef2505149606484c3097a12dc00a816f023a0ee412f84631a12145c0b491f3241a303c74483f31d9e09f48ec892705564cd212fc557056a30cc12f91aa87731194186927929ca145c07fc4bd01fd0c365298a5518b6312c1dc40ff981e0ffc20080ff0cc22c3c58a8e7f18962274481875e81ff26d41868add15aa02ac73f80fe887300540b7811d019226646418e111cfe294c56b8b15087217345ae822903b3145455184470aae0762114c4fd044208a423186e71922145c42385250c6908a65ae85570bce149428b844703b308a40ec80c48bcf0eec2ab84fd108e124c2208c330ef2058c0f291db0f360b0499b8919066d173623294e50ebe145c3b085450b06149433486508a4b11fc51f8a490a0712d41f184dc8873384458a8c8315ae04741dcc30d0cc10ea61548bfc856b0eec15a8c290c124abc7a5430d8ebe1d842c1923284eb4ce490942218e9605a4909822123b108563b08bd705f5070e44e8ced041105be08e821501ee09d45c5816f14aa312ca0485e682df09d409a81250386005410a80ed02de032428a8aa30afa111c2ab8c2908fa10e213ac1c3042a03dc078816f023a032400a827503060ee452a8c4b07520c3411b43b98386005410a80f701e205bc0648aa3075328cc1aec03f186509d60e18015042a03b40b7811d019226546418ce514a62b5c55185130afa155c1dd8483172239f4150882f04ea1c7c5fd867b075215620e1c1c314aa312c5298c5b023a0854423830d8b461d820e1c0c90976130426484b7042a03dc00a81c3026a04b45c584cb06ba15ac91589f508c6149420083fd0619070e00a80c9023a05bc10a81c30976130426484b701da060c13a84630bf201c428b856b0db210041fe89f5061a1b9c4228a1307710c3658b8b0f140239fc6ee832084eb0d7458282748387) (ReplayFast.packedGroup 6 0x106431d91c30aba452431187290655026e06e82b70192005423181430136021c95f8e31190203c407b8a510262252c0038c41134226bc05383e707ca083c1068b990361029e00389ef13f6310465280a70b7a3692053c85b2a15026e357890703aa029c04d907b1e9613720a1c46301ba0adc0648015098e204409b850f149e29345298c3518d2320c6a18143071e190c17683f7010e33521fbc6af03aa1abc051892725aa02fc366895f0be217ca0aec1ab1df1037606480dd0356057477c40dd82ba0adc5d18ef901ba0f44014906712923edca4b8f4b001e455c94642b39746169c2ba9496844f00a483386af03e20aca06ec0dd02bb005425584a5056e03240ae81ab044e0fdc19b44899b4a3c64652447787d6235c1d143f788ca04d426494e51ac62934529806f19ca320c7308181039e1b6450f433797ba1abc2ab85a9225630cc79392af0469089e09a84c908c62a8c6b18a4d14a601b40438b8319ca320c73085f9039636941138e550832441a0eac01b292e1dac0f488371caa06d4139847708620f020aec2b702ba0f4419b81d51a4a0b541d58cc706ae04241b643ab87a23a5458283051e95075602280a9198e028c83d824303a901161e88c331e860c1474a8044866f05741e880150956129415b80c9098e204409b833701e245c412394e5149a294c6348c83071e060c173806d23da0d0474a8a1f083211e2123c6af0aae091a19bc0c9098e0adc6568ed9088e1194850415d856e241c00a84ab094a0324231833707ee0494095813102ba2a8c5288a53188227ec64183ab194a3694244818501da13742dec20d08520c9a26ec6af08da3bcc20b8d250ec60aec0da9342891301b40438b830036525c8ec81e9036a39520aec3f7026204ac0648015094a12ac19b8463056e12dc2618da51956287c4f98ca513421b6403e83ab132e26645ea8c411cfe0d440ae88d52a150fde0648015094a12ac19b82b7120e0fdc07680f101ee12245518a531906060c03680871706105c23682271caa1034692448988c6005425584a5096e130c6d285f9194a26640388c4113f611b4106804f064d11b63578ef3082e05bc3b1843985824ddc83d43f78192005425284ab066e118c15b8181132e26646418bd5188239fc52992791e562a8c65584b713420d440ae85550b222354a62865082bb0e7c2948f9b063205721a8c233088a234c1a8415d8d5e53342d4815d0212461219bc4c7102204dc5518a4d14a631a464183150bf23692188c30518650b86312856d0a66464215bc0c9002a20ac84480c9002a20ac26686e1098e14546588a5314aa1c4c38c8c8318962f9c29283ab10964d242fc40c981920ada0fdc67706ed03260fd80c9051e0b84171c9311f0d0b8600a84ad01f238c45298c831d8603720fdc0c9002a12b407c81fb173e208c9de42b997ba208c17082e31af60d5c15c42e397ba208c0b6835701ae2c141b682d90b8107ee064801505c6208c5ee84fd0622476c0fd81251af6385494183571a0e0c1c16a8e7b001e1e04207854b0f3107ee00a80c905c613f44118bdd0622476c256833d01f20fdc2328b7b0c062b4c56e8ad5176a30d46708e7f04d605f41158489066e01b420c842703f6227483d815d10aa0b5c73d8377067e11e475a8e2887ef005406482e309fa208c188830b005e05747e3847308da1c1a19bc4dd1c72290442d8abf11ba1b246aa431f81f2060464b899719062ed4529826b0f0a145c244844d1c710c4625687b285c712b437089c48193032415bc933219103260648931120e04744988f8712622fa42328e1922290476357903125a103260648ef901920054266811d026a1c7c3ae8add19c231ec15b8bdd05c62fec16a8f4318660dbc1bb8cc7060a4b0a171c82306220b8c5ee8b0518660c1473892c9262211e468382d915c10c465ee8f4b013a0c1496192c885c72f742ab8c3305c30c14957855907ed0ade7188aa3031317e40a4c4ab0ad504760648bdd104613f40a480c909fa2f744118015023a118c266808729aa1d8464480f715ba2b540928131140231ec73f8e150db238c45f082e713d212ac0c4411d89fa2f7441182ab02de0aac08e82ab09fa0ddc1b98b5d1e860adc1aa877b062216f470a87c90e810ade1bb8f4f0f020b84171907b23b10aae27e8f4b02c6026c0f2933683130b4c18f416f814e249c83d9184823b4ce40db86ad1caa0aac32d40c981922fbc06e842a81930054370816f002a1b8408e83d1026e12fc25c80c919063b0c0c180ed01e203dc10e8188848f0ea42d485a7269a20c411a421d899a47b43b08e97143d0626519803f1e4e0dcc00780e50cb505be28a8a551896180a08ec4cd29b604dc26684bf0972032464185f9168e3694255885b1c62293c52a8c35189626346aa40c995ae180a00ac16f023a032400a81891256087412386fb25a24b14a114247819205bc10e84c5048e1c7c5db8336843b091c08e816f0192005421c82b7097e12e419b8463043a021c6388c0f1c49087600a811d056e12dc0c4821d267209d430489271b7a090c6c683c08c1318247448b5d03d2405476e4609925633bc63788ef27e61e4c626433782de091c09b811d031224ac1e8825924460cdc5e68ea501da1fc416c91ff29a6060419f8345132a0b9c634838a856f005408e843902de091c09b80c9056e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24d4576402589d600c4233832705ce0ca4328895f004a0b2c1de83a313f238541d785c3126a341c3cd8834813b026c0188087005200540ef8847162e33840bf812b00e228042338327161e39fc5868bd5073e0bec03e8fb30a66257c73587788137005401481df108e2c5c63d8a0119c2027404d81df108e2c5c63d8ce1026a08dc0c48e30813b118c0438cd329d253940c283270db212942558423143d026e00a8029008a026c0538941120d026e00a8029008a1abc3a1809b09fa035c04e86cd067a4cf4155846c81af1abc07680f902de105c21c409d88c600a400a81df108e2c3c73f8b17140233845868bd5073e0bec2a0807d00e20272064ca631f8901c603888e480fb01f401283288137118c00a8029008a077c4238b0f1cfe2c2c68d81371006026c06485550b22168426c862511421a1456440c9813603c4014801503be211c58b8ce1026e190c4b78803062a118c0228b0f1cfe2c2c68d8b0d17aa425c5f088a110b20324327856d09b20fd43d1884f0a79032642c8137019218fc3408ac88193216440181371cca1d4424383970d0237aa04dc029002a077c4238b1719c204dc321880308c62c3c73f8b0d17aa0dec038809b001a0bec2a0809d92be298c84b8be11f89026e014801503be211c58b8ce106f601c409b864312de200c18a8463161e39fc63d8b0d17aa425c5938be111aa143c25c8da514be32942a08454808b077c017c4cd18e900a6064802f01ba011406b80c9005e0374022809b0052419c1ed884d104a20742ea881705b2027407c809b005e011406480dd07b600a4833884d104a207440b85d505b202740a18015099a534a0a1c3db109a175416c881d104a07ec18d409d86ee0dbc7a5810906c6126c24a809d1ebe25aa022c09b019200bc06e81ed005e026c06480dd0062005435f871d15a62b745da8ce1028605c4076804502ba114c26686eb1b4e080c584826e82bb00bc06480dd0136050c022817101da005406486bf15aa39fc5688c3915ae356c56e8ce115a61c74017803101ba1bac669818100f604ac4af815d046611142f8880b10f61b0c469889c82bb00bc018801501921afc56e8ce119a60604095871d0dd601ec65289c915a230e45698bd5176a133404d80dd0c82085411284e70709011627581711e9602740224143802a032435f8ad51cfe2b5c6ad871d0dc2204409b82e081bb06ac4a740d79746181a054c64505763414a7184e481372e4c01783d5233200bc018808708ce032400a84cd0d7e1c749c38ad315ba2b545ea8ce1015639fc18c809b01f231140cd817d025604c44af8a630a7a0e7c1f584450ada464204dc02f044603240188087002a133415384eb010e119c35f8add015608340e583190332338438e818515ce03b40928d4d0bae0a0a01dccc71c4100d631089050c4500be064802f02ba00bc77c802f006a00a483382b7174600ec2328be707a2005404d84ad067a03e406484c7261a293c5268a5114a62ed461a8c391882320c13580b1045602a435182bb057e3e0421d850100da07dc1f680651e6502a607c8015067a09bc0cf875500523edc00780bf015201b40bd812f26922f0c34c92ff041902a67db83d115f100ee1e886af0aae49447db8796806b2e4c017c015013612b419e80f9056e032405383d1005e13243978135006a119481f8510806b132407c932b0d5e155c92885a9006a14442238fc706820d0c00581f905b2194c11a403581f21cbc09a84c9139a08b45278a4d14a62ed46728c8304de39840be804322f900be064809b01f20054256932b056e029c19e802f08ca00ec2888a4f149a294c5da8bd5186a30e4641826f0eaa02c40cf803500da331c0be80bf0262257c531853d07d60e7c30991490be100d61e880350c56349201dc015005e11941e884ad067a03e425b84bd098600d403680a9198e0274051907b017e0d5c7d083af1af6337c19787f11ade036416181cb03ee4e5433e8529007626ec5da86c70aca319201dc0f9188a08140cd819d1a4e0fa46d28651138e32942b687230d8e04c454a8624806b42241e8842b16ea00d416c803b0d461d9419f867719be0eb471540358b52169c1e88b75123a3e0c2a5854700760cfc83d8fa1024607e406c8dcc805f0f442ab802f034a3492017c6af0aae16a406e802f0616035c01a812281bb1abc2ab85a924a20f445ba881f255e152c2a3858920f63e8490240a7802a12b419e80f908c64afc71885b3149e2944529807d00e239fc641818102561a544af8fff0be1026e04d80c902ba026c15b8ba31df2029c1e88227005225247db94971e96003c2ba8e9f2706285414a843b0ef60b6475c40a79726026e06e82b70192005404d81ab09921cbc09a80a7066e11942888a4f149a294c61a8ce51a3630e46418e61229207340e881cf028601b4663817d017e03dc195895f252218820a1c1ab026a1cbc4a48bdd0b4e1574a38862681d7195c1b240a7826a1cbc26484631c624b946b18a4f149a03c407b808700e230d46728c3912a6257c73082a12292271c2f892d712d208fa04dc09b07a2029c0a180a9198e41ec1218357021203ac6bc85ce82870eac6928044814f026c1e880dd056e032400a84c7102204dc8b8824708ca53946568cd5149e293407880f700da01bc61a8c691a3630e41c782e706823a5419f847905ae) (ReplayFast.packedGroup 6 0xbe03580f90086005401481df00e22504017905480e301ac0768043004a0324054802900e2060c035812f0db2047c0b7cc49045101c6021807100d603e40b7411f80d6010c00d846501da009400a8517094a12ac50f924d01930eec55540a9808601ac07c8071003600946418a5329ca12dc2ff8cc7023d01c600a8045005101be453853911b2257c064406b803601c400a833d0086009401481df02f607e41018181030a07ec092807b00de2e8c1058843001a2c345878bb517aa30d473f82fb0b560334322928d1a0a4f148f6895f015215dc531822b06f2159c3dc831d115201aa105cba30fe2200432383c309d61fb42ba85791c2a337c0fb420383be265c6418e1117aa2b5c58a82fb0c06210c2d58ba31ad907e600a8029003601c40bd833d0086077c3a581f903f624d46b941fb830218bc10a80cd278907e6277833d03be265c6418e1117aa2b5c58a82fb0c06210c2d58935093e47920bdc33d03be1194256851718fe293c529807b00de2ed45ea8c351906316c13582fb016206044218cdd01a219c2038c01500e213340218ba30d9a1e3a038c043002a00a40ef8847161a2c5c58a8bd519c2312c17d81810c0616ac092807082df01b408fc949056501ae4af8ca514c6057429b85dd02de212a011c02309ce40da034c1f902c630ca021c0690036009400a802903be010c09a806b13ee1ffc397807b00de199458b8b0b161e338468d8c391cfe060493681b9091603c4299895f14de2acc8e8887b0ad222ac5a784d5121d01ae03580f1079a44c4819901715ae47b462d85e680d7077c35e85df09e1010e034801500d60cf42c885550d9a00a408f87ff0cca2c3c73f8b1719c2006c01281df19a6010c0fd820301da03c407b897702f63bf42a4420399a61af40c08d9709d604ac03d8d1312be111c0e141fb8ffe199458b8ce11616077c3dc8119068a07ec076947883f71af40c083c309d6049488941f989d60f0c2a48bbb08d20c4a0b7cb0908a642b20aecbcb0a7a21ec8ba406b802a00a4034811f0ffe19945858b0d17aa30d400d8b1719c2010c51e815d19a600940b780ed01e203dc0bd854917763674196806a82f701a401283cd0052281c00a811f0ffe19945878e7f162e25bc00d81370712147c5dd847d06a60ab41c584d312b60bda0b7c0290036005408f87ff0cca2c5c670804300d22c2c5868bd5186a28f40ae8b0f1cfe00940ef86bd05f613ac2b68d13088e46420aec7ff03be229c29992db0232236417d848110b603e4258411f80d2031601280150052077c4238b151896180c109406980361194014801503be211c58b8b0f19c231ec73f80430a2e539425284ab06ce287a023c8c91139010e66986d91b4d006e01480150062010c36684cd067a1abc00d816f20a9006e00a8043004a16442aa801b005200c40ef813501ba047c0c1818101e203dc2d08a33008e18843958651108e31240804043803600a40188025002a077c021817b246a03e425680690992061c64b8a4f025a049c34a4069803600540148031004a010c0bd9235181603e40ef873f106617bc2f585ab0c89010e00d80290062009400a81df026a037408f8181030603c407b8a33008e010ca1d8143108e2c3458b8b0f17aa30d44f18c7b1cfe04045a58a6302ba01a442b88590a7a194404ec56d07e901a645188e111b2142c25288b50e4a0a8a00dc029006200942ab801500361b34266833d0d5e0274034401b805200c40128557002a006c0bd86af050a1dfc4a080c5031316a433785d8818b2e8c12f82b5292d006e0148025002a077c4238b0d17aa006c07c865d1b2e0e7c09581311f0901a62ab86af0e86031200dc0250aae05ec034801a818b0ea412284f505e24d2c6da40a79e96105a00dc17b0d5e00a401880250aae00540538665162e31ec28a8517096e12b400d83a9048a0b349a583c0814f05ec0148031004a00540ef88030ffe029c07c84ad0a2e0c7c527812b0189029e27e86af0aae0ea483f80a682f700a400a817183be31d20b7c76b12821cfa0aecb4b028650ec0ef864f0e56189c15187fb09761de445a90ae82871fd42998622823f077c68d8b0b108d03760ef8d6881af077c62e40cf8ada1c8c45480cf154d03160988694814f20342ab83a916fe1d0c78780c4813b250404dc01b0ed1009600a802903be211c58b8b0f0156280473f802508ce021c1948327164e2f8445188591b2e01f607880f701f20b4c4f289e91296181402781b1041501c65d1928d299d00960128029002a077c4238b0f1cfe00c4231807101da03dc07c807d114221e401786af1746105c350949680fb077c4238b1718f6338411b8e31095615ac5c585f880e300c42318025005200540ef8847161e39fc58b8a01161a30d45ea804501361dfc14286cd12820e7c17d807d0b56479484b8be11142216429e8a5b14c6297c04e807110950276362853f11be29944418d6a8137077c4238b1718f6338408f8237029238c2038c67d07022032012c029002a077c4238b171402026c0188467010e0ca4162802501da47d401280f7005200540ef8847162e280404d803108ce021c1948b0f1cfe321436c89e9164e2f84169402581360054014804503be211c58b8ce10062021c6748467161e39fc5008b0d17aa01c40bf8125026e04ac04e86cd0aaa164401290ad0e86)) (q (ReplayFast.packedGroup 6 0x2c3c0558a011cfe0c9c1948b271fa201f2026c015009a00c201dc1df019a00c44238b1718f648bc01d80f101ee057483e84cb171604a20aed22f002a01cc4388ca5025332ec915403b819a00c400a81df108e2c5c63d922f19c240f40a4803a819b00bc0ef8015011209dc022907d126a04cca6140cb802a01360ef9046805f077c00a804d005e250449f80310112032c066817501da15244009287161a2c5c5858b0f17aa338461c8d511cfe1eac0bf911f0b7e165c094852d0a564d245e1895f02ba46a46f98a2d09a6228c42d8da482bb19fc53493f705f5033601789410062032c00a81ef0786022402681df111e3d7416a8d4b019a1ffc09a8d16819b013401789410062032c0f783c3111e3d7416a8d4b07e612dc0ae802f128200c406680150112077c4cc8e111882354458a911f0b7e165c41e852d0a561fcc3fc9069155e269c53381b1040e07340e8857282bb00540178941006202240ef948502fa049c0ae87f30ff2057c29688570b6a16642aa859114e636045ea8b390746226443e8cc082bf049c00a808903be2b0c5e58a7f099618c428d8a730bc62f542aa85c50745057601789410062077c00a883d16162c3c61c8d512182447c296852b04821c9c6f9412b802a02246208d511cfe083c2df8fd1036100be0958031008a057401792ec82bb00540ef8847162e31ec67084c902c248bc2898f49094a369450f814901e203dc4388b8b20f9052600a8181024e465a095c1df002a032c09581be8197119c065412b802a09dc0f7874c819b005404481df01f20cf42f1851b0256052441e8b0d162e2ed45ea8ce121220beca42817d145a03345e141498256114c7a4801503be022407c833d0bc6146c2da87f30ff241a45e58da50996129c0ff412b802a077c04480f9067a178c28d85b50b9204ac41e87f30ff22f2c1af84cb02be129c0a4404d83be0054223815d02ce07e44a0893f0a3200c404480cb177605d412280ed250e2c3458b8b0f17aa33846a88e7f02fe447c2cb90ad024a01340bd41f9808a05740fc816725d907e60ae844703be005406581bf82ea03b482340cb802a022407a81df108e2c3458b8b0b161e2f5467080ab1402354473f83270652447c2df8597215a3f445938cfb00a6352403e935d02fe032c83187f325b105ee35993ca8197005404485970b7e077c193832900a601f40bf86b31c3e0a0406580cd156d059e0ae81df002a03e40179047006100be07c81df005e211a0aec44703be05740b0803102ce24fc0df8847002a022458b8b0f02f602ac6a88e7f101a1d8c82641bf83be111c0b08167127e00c40ae8767108e05ee00a8089162e2c3c67080ab1aa239fc10785bf1fa2228c0cc885b1a9a06c407689a7171605f20b3c01503be111c0b08031011203d40ae81ef02ce1fcc3fc8bcb002a02240ef904720fa04b436c4167802a00c404481df107a2c5c58780ab1aa239fc106820f0b7e3f4445181cf10b61d340d88323134d0586264855282bb111c0ef812b016d052629884af03fd04ae19e80f9002a2c3458b8b0f176a2f546708e7f21220bec1cf9485215a3f4445188a10a36172c42d887f04ce1544956411f8a820faa043c80101ee021c08f8ce1030604bc9a486d90db62c5462587610ebe160c2a29136823f2b7458b811f0ec21d7ca8486e70fe6160c17c411f95ba2c5c3b085a31085037625484a30167349c6d28779198602ca068c12b01931504310406f8db62c5c63d926f00de031628a851709862eca059c441108502a669283ee812311849dd407b87763d0c7e3406f88922eca021c4cb176500ee25284ab1b4900e62669018805312b40ef833d161a2c5c5da8bd5186a31ec374826b05f6237c60a851718a6034424886c9005100be25681df067a2c3458b8bb517aa30d463d86e904d60bec8ca88df1b36305462980d1092200a620d8c62804b1fe48348b512569006e0b0916a802b00bc0218025005200e406281ef002a03b407c8090802b031401780430036005401481df015241848278181030a049c03d91ed000e254c4a5866114ce29fc52d8b0d162a2f5401d87730eea15bc03785c505f61644425889310fa1cb4345406f8c9a1554454831c807700a4062802f0152061400d8181024e47b43308b0d186a2f54830807b1296296c03681ef00863bc401c8025002a077c22a80b300de00ea059c02f0052006c0549061030a01ec0c081271296296c06291ed0cc22c345ea801503be11545878e7f17963e5c0ae85550ff2003201dc3c31ed602cc4d8833f074200ec08d836c80df0cf4037839e81670c4405940c580720312054c01501ba00a201cc02f003600a401c80698ce603c407b83c8807300e407c80150052006c017803901e201a41368025077603b4021806b015204940b081670306003c16b919b01770eec69940a98e7e0eec41986450c8e378c2ba857907da0b54406887506da09ec1ab81bf001d01ae07b80f108ca26646418c4114a648bca728517097612ac50f91ed091101a623284cd23e2180c26084bb15ba08740d64039803600a4017801503be03748278c9308ca145c0a494e4805f01ac07c80f101da010c00d80250052005401783cd211601a4054893f07122e8c74f851f198e2eec1228977057e09e43b3880d20ce00e4a7e40a989de084c30180bb15ae47b4038cc5b0451) (ReplayFast.packedGroup 6 0x11740fa8a5313be2b5c22685130afa120c6f0829b0e1e1a0c02185250ec21c5470285a300e6030a021c0f90df6134201dc00101da005401780b5000e00a401d806900f6405c021407b802a00a400080ed005e02d4003803b00d203c443880430e3e2e042f34043802a0004076802f016a001c021406981f21bec03d403b800203b400a802f016a001c07c803b00d1001e0178001002a02240d68a7b162e001c88f40698052000407c86fb01da005401780b504fe08ac043911d000203b400a802f016a01a4021c0f90085021e01780690992000407b80f1002a01cc0bc8871194a19844d98b1713c631ec14d82a1245e3452017c00101da00540188089005e032c233808720ca1174766861a810f000407c8029010e033437d9164819b00c40658467005e0054044800101f203dc078944518f226646528c4113f635444d3820f065216642018f9a810f00c40658467005e000407c80291c1a021c587893b0df60d22065c02f000200a407680150a4605d2017c00101f200a407683bd005e0f74026c93b0df6149c82589f8805f00a418780150062022400086e5202239f456b8c5b1b021664003c5af108d0006003800108c60054045895d1b2e06146f4849308822664708847f13f62c54565832706521de421183fd1a4d00060038001009a005401781751a72032c78088011e96046c3a580dd0132079406640dd800e005422e8a53249a2ce4026802908ca123498540cb800e00540008d39009a00bc0ba806d0112032c7088b15108a3d2c08d880103ca1d2c066ceab2496140a065c02f000e00040268015011201b422e8a53249a2ce456b8d3902ea00a40c086d5024a471c7a581e51d560cc43af848d0e1e111c8ee404d802a11745298785249a00cc7088b15053a349c25c84a3074d00ce92680150da617b48e3402f8002001c00a8b9f1ee204cc262845d132a38440fa89df18d22c542268459108a0a743fe89611a4e120c240829b070e013c17f4001806600bc00a800102ea001c0c28f011c221fc41dd8f4b162a476c25b84fd072634241ca4033805e00540008175005201b40448033108a0eec7a587f1060a058c2ac928280670054044806d02ea2c5c58a8ce118960604092804d0ebe1d8438786cd23b206d42398eab1da207940f4800f0caa00cc0e2404d859e06ec8ec402f8002001c014802f030a365c78089991906384424984410fe239fc5298b150f0a013402984fd003201f63a1892d29e236ac6cc83830d3e1952029c78524f2542483487791b4a128c071404d802a119498583931142128c089402f802a0eec000806d011200bc24e876115ba2b5c6708c5b0302211409287f1034a4a0a017c01501120004014802f0e8624b4354402f802a0004003802f1a12223458b84a90946338463d818124f22efa017c015011201b41dd81a8800300bc0268f690002010e1ca8c328077010c9dd400180760002026c02f0052014c78080010df601f2000c007030a320c529922f1c222c546cb844109263c0400080cb002a06144cc8d511e021e7c2cb4001802a06147088b151332354402686610002000c3184053805e00a401d86fb00a606047088b15108a01f661983950ffe01ee4968ec480a700a401d86fb005e04d429d801500fe132c01d802f000e13243308b1718f61454021c44700f500ee00a807f000e010c58b804d108a2cf453d803b0882124c0178053132e320c5da8a530f0a48bc03e80cb99b2204c06e922a80fb0054039807f129a1e7c3ce858f22ea22842d6942b04ce128c95640538fe200ec2208493002a00a40a48e731de22c744098de30f3e1e741f9858f22ea092a021c01519c231ec9f88181245e010a026c007099200ec22084932a12198466c84cb0302325c64184a909461b7201dc007002a40f442384a909462c5c6708c7b029248c2017c0070b760052003c0290062001c18783b5000e00a4187802f0c0213da017c029000e086200cc49d2031001e0188007076a00a401d80078052001c00a8031011206144cc8d5113f6310400c83dd08ce326c37d820f041a0ca46a4819908061c2c13e8ed108fa093a003c015006202240c289991aa2447c29685970b7e384458a8c41005e176c64d8fd71a92014c96c8301088227bc42080070f8e1f144ce402f805200bc01dc1ab09ed00be00a8031011206144cc8d51223e14b42df8e11162a265468d8ce5132e2f5401483c31b2e11042d6857f202223f480c81b9099624ec01784b7051500be37b852118522eec237870d193100a600a81df005e00ec0268847162e2c3c5008d511cfe00a407680b50116118c193807d1f4e416c17586d9165a46d203ec04d008a00a407680f9007601f420b801503be211c5878e7f016a118c7e88b171402022c194832701ee03c46a88b0b1a362c3461a8bd5005e1d0c27e8d6716fa0b04092876b292e1b3433e80cb0a5a033416984ab152d033600a89e513d6252c2b182f302861de2065c0150b260fd4029836480fb00540ef804d108e2c3c73f803b005203b405a84631fa22c5c500808b06520c9c05580f5011e01f2014c01503be01344238b1718f6338401484150daa37fc926913a8053013400a81df108e2c5c6708181024a365c04580cb007600a401780450e8647642398250809b00ec0ef80150062022402680ed02ea119c42380f5162e))) (q (q (ReplayFast.packedGroup 6 0x10c2318015011600ec5ee8ce9133227ec19482c51a9501a601780310086118c00a808b007603dc2648c110c32294409684cb13f627d44f483292a1610146c24043800200ec017804317ba03e46a58c3305b225c2021c02f00621324000803b01da03e406594d10086144c0178031007603c407b80f9026a1cbc03484c9149e293461a8ce51a3630e473082a122920264652895f24aa27242f883e525ae08fa04cc72f026a00542b181db06561882034c4c907ce113443f8511149a339461c82a11942242c4548cc880870004017803b01f253440768031019601a4226804280d300bc0188001007603b407c80cb0956129407b80f11b4a0d7465240438e5e04d40178031099200ec07c80ed000221fc02189dd13c239fc5b2804680871064018872f09922f74150822b04f206d47e483f0807700bc0188043002a022c0c28c8314a6304400081af000200bc0188043002a022c0c28c8314a630444118463133227ec19382e706522b5c6a8803b1c6237a4917808717ba12ac25b856b143e06f470a89f313ce0ee4498900f02da00fc180877324ee015628d82d2808700040218b6b005e010c01d800100aa049409a8825078e00c484c80cb186636e418292c31ac10156a4a804300021bc2021c0430c062b746708c7b005e0152032cff511b901560188181030a049c00a807f02b9011e023890a808700bc0188001007601540218931201e04d464b802f000200ec0218931201e12dc41183c700ca02640528db91e962f941ab832f06d9010e017803100aa4b940214055807600bc00094d100aa019404c8c3280cb0f1c15c8bfb09f206d42398ea90ab201949124055800200bc01894d1026a12ac252801509921cbc034817d132e26544cc8bd519ca346c61c8d511cc245240608d6b00aa14b42fd859308ee38bc306812080ab00543bc8029100a015409040c18e5e132443f8ca103ba242c46688cf0bd101a6000802f007600c4a68872f099204d425584a5078e0054036807300fe30cc1828341088e03046d28a19194a26bc2a0806903c239844ed89df17aa356c23b858d0c4101a6397864f00d242b2060c87f11421cbc598806918724d6a034c01500fe01cc09a8b33167a2ce45ea89e31ab60a84664854101a2163423b403b802a01a424e883900d23da40348001104a00ec24e876115ba33847788001005e00c41e382dd1a76030466f83591ac20d5c21e40c1800200bc01883c705ba0fc41aa8fc909320dbc6f386770f2a0cbc196922480770054034802f006212743b08add19c2521456b8d8118f62b4c61a8bd5176a12b472b85fb212209ac1168695088a00ec06085111e921134a158da500fe146c5408cd907d639242e240c1845a12b400a948509820a340be807f10e225345a4924680d720ac8434069800200bc0188069002a022c0c28c8314a63044231806a816b07ac2cb4091898215ac4a68ca50a8225d2035d2651f0d01a600086f10002043401dc02f008600c42648015067a12b42f081350e5e273411780691e92113401d817d132e26545ea8c39229200a2034c4ad002a0304439403b80621134264833d095a0054039807f280650aa017c00100d203b407c802f044600ec065923701223e1a01dc0010446119407c803a805f00040348bdd01f203b401789370df6426447788eb1a96464c7ab402f805e01a40008bdd019a005404480b500d624c46748ccc819b00047098d4b0a4e27e4205843108f500be03480f901da000401780cb016a24c4000806901da03e406580b51f0d032e5ee82dd248502d605a84c914a2539205ac46501f203dc0788015011231046a8820f0766083412981cd194a269c2cc85af0b3e16c41208f9b0e4e22a462986cb16ad01a60348467002a022405a81851936266462089fb1aa23f5c107820d06524f0c6a481cd08060c047cd89a313dd02d60348467002a022405a8185193626646418c4113f635445298fd72306463c194869b1b86300c5fc40b580d2119c00a808900020f2c7098ccd026a05f44ca899919c2339468d8c41193a00548c78089230604d439780b5099e4092034c001078e01a4065908d00d2000411184652775032e06580010446119401dc60315ba2b5463d80870075032e000822308ca0054044849d0ec22b4c56e8bb519c202ac0be820d231e0a1c26581cf176609aa034c00100d224dc3728cdb002a13241c940c38ab62a9205ac015026a02243978cc52306287c622918f076640b45529025045a15042ad848b11f62a82043c4bb094a1442034c001021a00540448001005e119407a84c9008604d4397817d132e26544cc8c8317aa339461c8c4114a60a848a483b3198a14442418d6b09561de401488050241010e00094d0807700540448c411cfe083445181cf10b632ac4d0812a805f384c84340299b4a349c66c85f1000f14cc17d40018052000407680f9005e00ec00380430df6062c0348d4d1de6090c12281b3036a0f841b983630efa0b941bb40438076000400a8043108e31d4587859f1aa24f0a03dc6fb1de501a601780150076118c045800101f200a437d83170bfa16e40cc8c4318b241d2003c02f007600040148007034201a400a803b011600bc021823720fa0a645f84043802a00ec00085a30b5e1d846a993c2807700bc00080f901da00a400a80b5000e00ec0d58133098a) (ReplayFast.packedGroup 6 0x224039807f00fa3d24226806b09fa01ec04d93a70c9a216465486d681370054325855f0e2e0344653406b800200e4035802680fb009c3018add18f6145c01c407b904a05a41854039802a00c404480010796009c017803901da03c407b80f920063c4c1bb84510a920b14205860308f62b7456b8419086628046c091af016a0c9201cc001004e00e422840698e2608f202ac9b70be100e60188015004e022401c40358d561bd499e4027805e000401a8055126201ec07680f9004e1bec2fe88ef04fe23ac562824325ed009e017807b01f2000402a8035004e01a42318015011601f47128035000200bc02a807b01f201f40348931004e1294976813708c600540458fe3133227ec6a88e7f06521284193407d92621d0c5f78fa30eda2034348868f187e3e3203dc0a5006a01a400a8027011601ec1bd8c8314a6000402a8931005e1d0c23185b32616143c053809b096e01f45be83c1267a090c13995111ca90296052803500d20054013808b00f60dec4cc8e7f00020154498846301821bec55640c1804e01a42318015011600d403d837b133227ec19483271cfe354402a84a309410296013803500d20054045846300f60dec4cc89fb064e0ca473f8d5100aa1294250407b804e01a423180150116029403d8c7e814b000402a8931005e1d0c01a80271ff203041cc407b80aa00045f78931005e1d0c01a8069002a12b40528fa30eda0e4c40686911da5015601a802700d2118c00a808b098e015409b881100f603b4066850f149a294463489fb071a0ca41a28ada819b009c01a801500d2015409b808b098e118c40890f905d601ec36c80ed05d2038c0008cbb126e1bec0e993df0bf901ee00a81370116131c231881121f20ba497880e306f60ac44ca8999190631a44fd8e7f14a60e34194850f09020ff450f8c0f1fa22a9202ac02f002a009c045806908c600d426380e300022e8c03d80ed01e203dc08980a71ff24e0c066810d024a419c0d98b7d1b621f24366802d11ea09145c483750f720d1402a850f149e294461a89fb01623e9c2274055898e12ac2528055141e335c1c386d905d2287a089c4c708c60054045802f29ca037430c8a51025e4d246208e7f1366083485681e280f700040178015004e022c0348463006a131c0718393014e3fe4066810d024a05fc4cc8c8300aa01ea086cba30582475c15d850108622df432a8c3704e636c202ac4a50956118c00a808b13f6354473f8329064e416c7d390ad05d635ac6d28a6f13ce15cc2c9852d00a9038e07c8de8819b1aac0db80a31ca9029e0f280a681371aac37a80a3013501f67d0921280f7294c2874035804e01a42318015011600bc000803500fa24c44ae8c810a2e01ec07880f714a2368c4fd8b1a80fb00d40138069000203347c3807b88c60054045895d1902043428b403581c600bc03e8069004e000400a807b126200d44128169174619145be81d503e235f408985d080f700040668f87006b038c03e802700d20054045802f024603b403d84ab094a049c50f86d91a8e158c09889951332186468d8d51006a16c42c9412781ee118c00a808b10fe130c93c861914a204c44fd8e7f0db20ca444d89e91b09048e2318015011600bc0c28de9132e266426184bd17aa27ec73f8329215a0ff46078a1f1fa22a941a8856d0aaa0bea071c02700d2118c00a808b005e0004071812712624afca748c81024603c407b8a511b4631045f5412781c601a40138001019a3e1c091c01508c6022c95f94e91902043607880f714a204c45e189fb1cfe27d41938a571141038e0348015005e00045ee802708c6048c49b893118b2129406e810d01c6287c4128169174603b436c8645022600fc2e8835713b1048e00080cd021a00047c3411397ba3d3a086c069002a01f40008bdd004e118c62c80dd01c603b40868f4f03a5043607b80f1002a12941b58a1f14f6104c36c40e3802a118c0458c9b030a0e4c4cc84bd188235446e140dd94ee21fc9998a50819b2f74666407d80022f74013806908c60054045802f01f206144cc8c83188227ec6a88a5306520c9c9328e33199a033403e895d002a022c07c81851906294c93c8aa3000238cc231899913f60ca41628d5117ba0ddc1b78d0706ae0d5409180111c16403442a8c0313e614b460d950a80fb208c27e807c819b0054045802f230608342df84131c5e1a6c169842925cd01a6013802f000200c449e83d50a4e01a406089f9142e1384205837706de04241b187d5179903062338015011600bc07c8e771936266417482eb188227ec6a89183041a463c194869b0b2e0b4c34392e680d30004017893d0ddd00ee4b585f7075d009e0178001002a009c017800103d900be01780150076022ca228c8314a64544017803b002a022ca22899913f6416c6a88c41132a04cc000803107aa119c2df8c85019a166434d85971f4e0ecc10783290a56100c16989e514b2252c6398cab0ae615041a3823b12e900ee01781330356000403480ed01e203dc01d822304b21d846448add18f6057404cc92b07a20ce2034c02f0266000401d818119062b5c15e4043800a013c9d9403b805e06ac000828e805f01a401780310086118c00a808b000200ec5ee80f9013202946a582c5065227fc4fd8e11189629440c1875f05322a8a052c931201d0266000802f0062)) (q (ReplayFast.packedGroup 6 0x39fc02585910aaa015c1b0890d1be62a944558a2d17c1015e000802701de0f4c08a807b0e5e012c2aa87ff03be20f45878e7f096e133c26a888f088e42b4838404b80020f4c013811500f61ffc0ef883d161e39fc5858c39161a30d401780b111c24b6c46f8859115237cc3a49190804f000401383d32331009e000802f07a600c40138043009605645d181951fca064c7f38059139d012e0ef833d0ffe20f45868b0b161e30d46a88e7f0162238446f92db232a463445591911cde2f1c2298b4f0b2e0804934402783be0cf40178027100220fc5868c3511c2237c42d88ab00ad009e00080270062119c0ef833d005e0f4c05a80f7011a2f6c03d804b1386216c07684b716b201cc4eb9090816b000473c8038804f0004018802f07a6033407b80b5004d03de3ff81df067a20f45868b0b161e2f5461a8d1b1aa239fc05888df25b6465420985bf115619d46fb9190805f00041e9802f28cd01f6000811507a6149c4fc8a1708160dda035c1d1041100be000803100d600bc111935501ee02343018ad51cfe2b5c6c08add01562b4c5da84a7095e13342338597215a3f4445088a3041a083c43f807c81ef0004035802f0446142201fc00101da3f9c01f85e480d700041e9806b28cd03d6a538bb106ed03c65cb8ee281df0004400811507a6028426b8845032e064c58b812521ea25bc1c6802d21f9034600080cd01421422035c00107a64664017c00100d60f4c02184a7095e00bc018880103be034404688450dfe2c3c1748d5119562794046846701ea16fc1698ee281a300041e9806b0086077c01788010062033441e8b0d161e2f5461a8d511cfe104c2df80d101c7114c81340d1894e2c241a580c181e62f0a035c00107a601ac7098cf080d700bc25384af00af00040ef880109ae00c419e80c108ce20fc02b8b17161616040558a0118720234622902d190a4304079806a8183077c40084d70062030441e8b17161e278c6a885bf019a05143979024819b00047ec8fe1020d030600083d30b0202d60578fd9032e45bc7f380a580c6018404dc001015e0cfc16c863a811700041e98089822a406a03fc001022a0f4c29389f91eba137c206840b04f22514127402f800200bc08a83d320d60dda03dc001233900e600091a6805f000401783d309d6147c01c844713f2129c257833d006201ec49f93550ec202345698add15ae2b547368bb50156360473f820d041e165c85688a1114610b403ec05104ba234c2a8821480f70004275815707a624f40ef804b0ffe20f45858b0f1cfe2f8445080db0f7204641a29112808700047f540398002055c5dd9127060a0ccc7f38cce805f129c257802f007200041e980731c26010c5e685271eba0e94205836e80e700040188467067a0f4c0ef80570b02056c0468193032a172473680ed1fce00fc035883d0fe216da035cb0d162e2ed45ea80ab05f63f5c2a8405783be1cbc3ff883d16162c3c62d8c391cfe033c08b890c80970004018846707a616040ad808d032606540768fe70bc6016c2948e15075e1ae43f88369107a1e648c38b0e807300e48fe822280730004017803107a61d3400c8027127a1cbc3ff81df107a2c5c5858b0f13c630e46a891a3121e104c2df887f082100be00084a7095e0f4c25b8043007200ba021ce1313f100e6000803108ce1354253833d03be00e42c0872f0ffe20f45868b0b161e30d461c8e7f215a3e3c43d88f711b2215c42c8deb0b864eba01cc1df08ce12bc25384d51b4a50f40468e6d01ea17245529069107a31f45868543275d00be19e802f006705c4111402f800250f425b8031067a0f4c3a6851f127a111c5dd81df06aa0f1400c8665161a2c5c5878c350156354473f802701de463c8568413154a0d949d74027800202bc7488196803300040ad8fd8802b28641f489af1406010c0f04001806600e400a80570002118c00c80270b3e4f0c53d8ce1140231ec0c1832706fe2a8a013c0570002118c01c802700661d8464494db15ba0dfc61d401980ae00040258463002a006401c8033030a37a44ae8999097212fc03940018072009c019802f000200540ba825901da406200cc027006603e400c40578072009c000803107aa266c02b84670066360c0134057805e00540ba80ed000200e401383d513364064019c02f002a022c0ba80ed00720224018802700da000412c876115ba338463d8ec3030200cc0928f4b03ca015c2238ff70a2a09144b9405783ca3e4c5fe82710cda4cea01cc027007200540008bdd00d603b402b808b08c6352c162832913fe29e462593c30b3e1d82025c463002a022c01384cd0c06536c56e804b0b7231ec65d8e3080d7009c01c801500d6022c4ae8463030a40646f48999099a127423f85b900e727ec60783fd065101ae0008bdd004e00e4017806b05ba3d34846871d0ebe2b746708185005e000401c8bdd05ba349400a817500da01cc6198bdd02161c3496183b080d700bc00a8175004e13340358f4b203201ce000802f060a00540ba8bdd00da02242ac92c31a4a3c42035c0270c062b746708ad3176a133401c802f000212b4135822b00d605f4092807300f620ac41184fd061501ee000908680e712b4013860315ba02ac266802f08ca2dec10684b7240101ae01384cd002a180c5698bb5007212b4137826b15ae356c61a802f0002) (ReplayFast.packedGroup 6 0x27e000809e811300040ca40838002044203bc001032101560008196808f00044a2402d8002319c1ab83bf075e0cbc4a240278a561662012c08300ee2f0a009c001004e004c01284cd00aa4d5401684c70112524438e88110eae2b4c5688ad5186a30e41b08e7f1fb602f472591a910fe011c0588df301b611647e840478e3a4524454835f17aa20ac26684ab119a011c9ae85d3043e2b8a044c4c7099a47c2016c001002600b402a83d7011101962eb8d4c80bf00040568ca280ab0114012402d804a009c415802d009700041eb8cf0805f00049aa402d804a009c25684cd03be1d844568ad315ae2b5445388a9115630d462d8e7f232202c441e808f089a0fea012c0010026009408a802f07ae2b945808151005a000408a8376805f009c0098025005e077c00084c706fa08dc2238465014e3074994402f8002009408a8013077e055c01c808b15ca064403681df0ffe20f45858c39162e31ec5868c35004e012c01783610a22113422c835a805f00040ef87ff107a2c3c73f8d51162e02ac58581150026009c25b8a4b08ca00bc209820d011e37d2025c00103be1ffc41e8b0f1cfe35445858c39162e31ec0558c5b022a004c01384ab094a012c1b08121019e01545518d5880ab1194209820d01c63f44703404b8002045425b850b149642b42098ede804b00040138025098e12b419e801308960f5c7f4850902e601b423185111c3603745278a51186a27ec0588fa7222211142f94025800200940098157077e0cf401384ad00963fa428481930146118c0768fe71f42144402c83b70575012e0008025077e009c009804b02e500960138013004a00040ab83bf1fd2064c0518fe71f42016460c402580020efc009817303be009c2568c948027000401384c900261334390876115a62b745688c3518f630e4012805f017a034402a80b10a22116403294911156036c7ed40d18002009c26480130e4213343b08ad11872017c05e802515aa39fc56e896f13c612ac252804708ca1134a488fdb028a2e3443e8014808f2f8406d8046817b201c969405f8002004c266802700be1d8456e8c7b022a132405e851108c6002205ec001004a02f402f949100261334013876115aa39fc5688c3915ba278c39084c9095612940688463270e011c7e880db100a37ca068c001022a51ec5f9815317da08aca8f40bd8026133401384c923e100960008013099a009c02f876115aa39fc5688c3915ae316c56e8c7b022a1c840ef854d2932023c0048fd1215a20f40438be10fe6009202fc02700261c84266875d15ba31ec0c3405588ca3142009c00100aa0f5c009811515ca017c7a99168816b0004a53405f8002017c0098055022a2c0457283d7017a02d47d2916f0b16038205ac00121ea00ac05a40bd8002004c02a811516022b941eb8863112202d6016807f80020454030c36d162609e202fc0010026015408a8b0100da2b9409283d7004e1324a2d80ad00ae02bc86c872f08ca20448a880bf122e29345288ce518d230e4620940b062a392c0d1820e8027000402a83d7004e1324256807f054a3f7c408872f016a004c11980bd088e118c60e8fd9160245bc8bf8fe70d56018402f85590392308205ec5111c02294473f8fd0802713240a2881125e21cbc19e84ad017a2d645aa8b4d13c631ec5468d5b1b0230e48d18b8d28161444313914908b6107c02884590ba6004c4a640bd867a12b4058918d1bde113470040b580020f5c05686af160206547f380630b4d01fe01384ad099211942888a4f14a239fc61a8bb5067a42b407188a3114237bc42d887b088a17c4693919121220cac9d740558002009c26481df1282015403f80b5100220f458b8b0b12de346c61c900f0e5e05141638629229218fca1d8cfd1ca221fc99181a705fe27c450140b58002009c4a0805500fe02d408a81df0992022c39787ff107a2c345858b0f186a30e41b08d511cfe243448788a7115222ac43f8e6f017a37cc552935d0da232ec16480b117e61b3490e40bd800204547e882f5001102d600080ad017a4b4203fc055004e119403f837d0117000408a83bf00f501fe0ef84c90e5e1ffc41e8b1716162c3c63d8c391cfe144448688c91145015e00083bf0169015600081df004e132402a804b00ae3f7c11b83ce80af0cf425681df09921cbc3ff883d161a2c2c61a8c3906c202c48c688df2292340a025c33d095a077c02540558002009c19e84ad1282132402a80ad25a21abc773876f1002196438786df149e29342ec88a7115230d461c8657016237c4487405583be009c256833d0992012e232851114a239fc85688c6804f0004013811507a603d2017d2691c5e080485640278002009c01884cd0096015c9aa876115aa39fc56b8d8115ba02ac5698c35005e01cc233808d215a22842cb820d10fe21ec02881e300aa17ca039c0010a11015e02580270062133401781df127e2ea4456908b15aa229c454846726c1012e013822303be00bc266803121d62b4c61a88e1115a22ac45488a715aa39fc5688c3915ae316c6258721231a02c442d8e6f0cca1fe401288fb0be607442298cfb085d009e00083d30062009c08a804b0116010c03e80d1127a119c40080f08097000401383d3009624f4a53948b00fd012e0008027022a0f4c01881df01de02d403d872f0ffe20f45858b0f1872)))) (q (q (q (ReplayFast.packedGroup 6 0x4a4031872f0295018e0668037001e200426b8013026e018c225837d094612a4422844d161a2c2c5878bd51872354486092b9121a054c0ee81ef092602720a9c441027f22c40fc4137893a43ca031c1290392076c0c6806324a1044e09c91a081ef01dc068c5790319033601b8465001e0df401bc013079a00dc62f40cb9b0226fa01bc00f006e028408340a3827e258a024c00527fd00de01b8721001e2004018875f15a230e495c8ad71ab62b744b789e3002621ec05181451f820124a1d40a3806e1c84007880100621d7c5688c39257221fc43d84d72182243456a8e7f15ae36045698bb5093a06ac0d08d11090a11040fa81ee806f004c49d8031001e20041e684d7019a522c293872f028a111c5dd81e908fa00dc0f180a9169221ec0e3883d1616075c6364037a3fe02bc0e481db031a020c031863a801f028c00983bb001e03dc16e80cb1a4a03c41dd928301a2092408983af258600da07cc8a511d9032e00983bb0146003c07b80f9022a032a068c3bb017a03441ab8d6f1f924cbc6b040f98026003c05183bb01ee132424e80f90eb2111c099cfc7017a06a207cc49d23e103de11191e281df349c0e1409b8412094c14f402d826e054c099818c801f003c08a8165001e0eec08a8f4f17221e04183802d022a045c0ca82d702fd00b60c884c903b2028a007c00f0146064431980a3032212743b08ad718b600b4422890101363a1408b402d801e028c24e8191099243ac5bd8add18f606f2007c00f01ee00b204dc7f1077608840c680ee801f064425484a3014612740098721099243ac5698ad715a22f546ad8c39001e1ffc0ad8d4522924304486887f1766349c5368b4b0136187ca5185631786146c07d83ea813715b41ef400f95a230e456b8d8118b6064426480a30e420eec07a809b03da1fc43f981fb072a06345c88f4f0f020c1c6b0835706aa003c7fb82d701f107ee56a8e7f15ae360423280e31d0a42b40f741eda182243c43f883d088207ba0d0c49d035607b46884191834206420fac45f210506861dd87ff034203d47ae8f6b08de011c1ce8113067506861dd87f10ffe068400d910301ea341c089818d1ed62e448e987808323028c0098335061d027643f8d271696036c459852d0d7602720adc5410321028e00980a30de104866d28a0519b20d3429987ce8147028c07bc2d5077603dc74e40a38212015c00c8013005a1cbc3ff81210dca056c1dd81e903ea045c05181bd8a22111c0de80bd1f8d07e650f83e9154a2d14295859d07be0fd2051c72f0ffe07a40fa8013149e29345298bb519ca30e41b08c5b1cce243c486883d10fe124c2208ac319b22d1405188b310960f94117859d0bea348c13440a38462371c05180ed00ed07d63ff84650a2202a45288a5310f631046a88c5b231e104c41e81f19786071a04dc0af03060634041809a83df21ec50f80db14da14b45c241ed8882071c5368b850b5e16b4729835e8243006400986e502b6342458b8c7b0242045437d8d4d29ca07ae0d981948243015c00c87ff02b63424585836118722c5c63d89e3161a2f5400986e5094612a493c94e517660fa409089b5168a1cbc8d1890d03ae04940a0818517860784076851b053e18dc12d860f07d5075e3978b0b1a362c5c4f18aeb07be1892090c1d7031a04820f4c541234604ec18141e3804a40b44df8d81082616fc5e141dd894612a406d40a9966a2282016c0f11a4a00b405441bf815e0eec03b818d034a4c14738409b860a0eec2bc809a82b7004c25b83bb1bda12dc1dd815b099200b40d281be82fb03c46bd83af12d610fc78240d38986034a084c3bb02a604247a581130266022208dcc2f0cc9033e0be80cf025a05ec08d805483b702bc04441918276189201cc03902fa046c082405d80ba171a09ac5790c5a1df431d4095877601ec0c880951e95041e1e6810702123d2c08981350111074e08a810c839302bc02a41c58252053408980548013161c1168bc2800300040044041800201020dfc001199d06f60008a2a83770004a3a41b9800235020d6c0010b0106ae00083d88353000454c41a78002218a0d2c0011b6d068e00082a4834300041e241478002051a0cbc0011d6d06560008bf28327000429a40a1800202820c8c0012039063e00090a4831b00047f3418b8002437a087c001021d061e000937c830b0004a3d4183800252ca0c0c001286d041e000810682ff000431c417d800251720bdc00121b105e600094aa82eb00041084173800252a20b8c001281d05b6000936882d300049c2416780024e8a0b1c00119f105860008afc82bf0004a0c415d80024dea0adc00128390566000941482af0004a484155800243d20a9c00122790546000914e829b00047f2414b80023f7a0a4c0011fd1050e0008172826f00047ec40978002025a09ac00102a904ce000815282630004651412f80020562096c00102a1024e000809282570004611411580020452094c001079d049e00083be812b000404a40ad800202b2057c001015d048e0008c0c824300046ac411980022f4a08bc0011839044e0008c66822300040c7410d8002064a085c00107a50416000889081fb00041eb40f980023a3a07bc001159d03d6000815a81e300040ab40ef80020632070c00101f90346000814c819f00040a540bd80020412051c00117d9) (ReplayFast.packedGroup 6 0x426409580c680d30144029800f00f600ec0268463002612743b08ad315ba2b5c56a8bd5140231ec6c08e7f11462284856887f10f61e140628aa30a2e034c1cd8b2102ae27bc30b94a50602217409b405180f60144031805317ba03c40e9405180760134007808d08c6004c24e87611d0a2b4c56e8ad715aa21fc43d887d0156360473f918f041a31148c1869b0b2e228c58f805100d1014e0318053019f03c4051c12703a5014e026803b093a31d43b086ed08822b7456b8c7b18b6014c422407b80c603c403d8bdd014602b404440a38076013403d8bdd00c6033c24e876115aa39fc56e8c7b01562b4c5ea8ad1001e118c00991f1201603143c28a77097a26d40698ef916421c740519389033e095407786170ada51ac54f40a3801e0134231864b0c9e03ba03dc06300f6028c05680c7822a057a051c03b001e0134031846300260c340ec80dd01fe53a203dc03b00c6127416d807b024e05d203dc04d0076127418681d91d0a31d43c284bd0926110406d4063807601342649245001d00ee009803b0df6018c03d893707323e8c8748fa080f7003c026846306fa028c031801300761bec07880c700f6061c5be80d5036e06d476d40d59caa3b3c095407b801e01ec02640c78076022a051c063002600ec37d811502e2090c4a4817b0ed60abc0884063802600ec37d8063126e1dc43b6868d0ea6004c01d86fb00c624dc3b8876d0d1a3e74336866b0435021608a80fd11de3534562837680c702144008062810b004c01d86fb022a069c6a6406f8b3a433c451404b8946078c5d9403b802600ec49b804a80770354007804d014601746848b1718f628045868bd50ffe031c09a84630b3601bc28b927900760b9c193813700da01e404284930a5a057c5e180ed0a820e8a01dc12701e20ebc1b88357007604ac0b08158826f0c9c19080851805031e0518135009a031c02e804d018e003c03dc4631a12136c7a2405d824e03c45d1814d00f6052402e818c8147003c026846309920df442887ff024e028c0d140078882001a06ac00f01aa013209ac04d001e118c1be805681c7067443340cd81ea060c0c680830269028e007804d08c630445288e7f1142018c47f87f3212e294c62d8c41149a33945278bb50992004c33086e7132241a40ee8b1d015201d405181470ab616745d340a9988a460c43340a380da01d40c1814701da07f41374063801e0134264804f88c62142026c013210a003c01884670026013c0268063061e20044228b0d162e2c3c5008d511cfe321485688a301c6228443d80a3011a16fc34d8ee30b3210142958b1f0a8a01a2051c00f0062119c009804f009a018c1878801108a2c3c73f88a1162e28046428b1518962c2c68d810b035a1c7436787570d9a15140cb8e03024a189a031c0310026013c0268115001e119c28287210ebe3a0c5698add15ae2b5443f887b10fa02ac6ad8c5b1b0239fc4518063011a16fc34d820d041e07340cc84070cc6353458f86cd0479018e01881150216003c0d687ff107a124c0e38f4314da05eca5180770b8604943318627041e01d42b8404d822a042c026404f8026013c24e876115ae316c0318e0d061d018e007803108ce013c24e876115aa39fc450887b01c6228c8568ad71b022b740558ad300261c84031808d231e1a6c8c0820d188a2c7c0e6823c80c7013c390800f0062119c24e876115aa39fc450887b01c6228c8568ad718b6356c5698bb5002606b43ff883d0926071c53694a30af6170c89988610ace08bc031404f801e004c085803108ce24ec6f68527086211ec1f9804f061e010c400808d1dc621145878d511cfe16642df869b114614ac8db404f8216004c49d85270062003c6f6843108f6103c20583f307da12dc233850700ae023402780a30ffe1cbc0f480a9016a08bc066890d16be50e451340cd8026229447340b583c6287a054c013021637b425b893b0a4e00c4007843108f60fb4207850701461cbc02b8467015221ec0f4808d009e0fcc0318485121a2d7c5b38b610156354473f8c45041e08348c7869b294a228c130823d1125028e07a807b031a02242db8bb91c15018e51d84b2809f003c0718ced1fad00de01b81ba801f003c03940379e4e04b2007c06307a200dc00784d70026028c09b8f290e421d7c56e8ad715a2278c4b78d5b1872033405a834502ae20440a292f128162e340ad848b1d76392c1c88491047e10b40278238819b004c03181371e521c8401b800f027e2044066413f80c60f44a3881370026018c794872101461d7c5688c39001e4ae443f84d7121a430456e8c7b15a62f5408b83d1006e2eac8df8783088e3fdc288847d095207743de813e826f00dc09b800f09ae1c843af923b15b904de00980631e51028e009806307a200dc00780af19e2213449b87f12802028c0ab80cd00ab045402a40cd828a135c009849d0eba2b7456b8ad113c6356c61c8b8d21c22bac7e0862721824ae4486842d00a207848cf83de8147004c031803708ca0f446788937109a50043f880af001e135c3af8add15ae2b444f18c7b1ab630e4051851121824ae4733887f019a045479380b5172218ec3ea8bd8819b2ecc0c98a6d028a15c431340418082165a031c063019a045c007880109ae04a408a8077024a211458b896f071a0d1405a409d822a04a40e44063819a)) (q (ReplayFast.packedGroup 6 0x54498892d009a01ec007804d002a24b419e893103be015c41e8b0d162e2c3c5ea8c7b1aa238cc050873f01ea048c41986450aba16ac2cb82fb00da03b408c401599e2003c01a8015009a01fc37d8be3014a2df206ecabd10cd01fe0078035009a00543a18d7300fe0276020800f108a2c3c73f8b1718f602ac5868bd508ca228c4508851249a1e1428b8879096e12e46158d2707062c840e58209033e098412e869710cd01fe0078035002a01fc27e874301e2037416081cb009a01cc3ad8cbc80ff003c3a184fd01e241ba020c00f1d8a1bcc81786a8802b33c4026801508c6040c020404f809a13140274041806a0104763804d0df60292020c1a3009a00542318057011a3b8c4228851162e2c3c26080ab18f635448c794e90d36300a00ac00f006a508c01a804d00fe00b42628845162e25bc63d94e5002a403c0a2838d022e1bec1a2811502e247fc04e4015809a13144228b1718f653945878d511616346c4b789e3161a2f543c2922f0a26128c1cd8da51a4e25f4502814b028a01041c6848b002a194414d859d045a095c0038352814b21145878e7f08ca2ab204ec0771a9a037c5cd919311d1020e0d2807680ff07240ed818d0106029201ac07f013a33c400780ef009a199458b8c7b01c200d408a808f014e2df499e880d1faa090c139812b1ca9023e0078665161e39fc6a88b171402118c0468ee30b7e1a6c0478fa720b60b4c60091b481df01343328b1718f638ca070ce33120d00d6007804d0cca2c3c73f8d51162e31ec3a184fd01e2037471980e1006a09d2070c00f08c60234771909711421664162885510f214a46cc8799105d037600787431ae50276039807f80fe33c204dc4ad067a39b42888049149e294407d80f3186a310446f902d115e391203fc04d00fe118c04e81df107a2c5c5858b0f12de31ec68d8e7f1fa238cc04d84c518ee143c807814508d6122c18a8d6b0ca1026e026807f03be027441e8b1718f638cc006c00d0115021e0ef883d161e39fc6a88b0d17aa01e6a52809a801b077c41e8b1718f638cc2318b0f1cfe3f445858d1b161a2f547188ae90202021c2558cbb1b4a26244f38079001a037432887250ada056c1fa851b01c103760ef883d162e31ec71884ab08c6021c5748b0f1cfe2c2c68d8b0d0e56425c5f088a102b62324440812080f3235484b400d83be20f458b8a01161a2f5400685fb05f6146c2a082d3178601e4194407f99e2013403f84c503be210c58b8c7b0cb253948078145009a077c4218b1712de0e341c782e7022e31ec05a80d39f12143a05ac34502e501fe03f9086809311942888a4f14a22ed45ea8c411cfe004c024809b81de2282020c55f08d6010431b407f83be013404e883d161e39fc6a88b1718f602ac5868c3517aa02d2000c1150002026c08a81eb032a0b5c03f409b83be20f458b8c7b010e2c3c73f8fd11aa22c2c68d89e301562c345ea8413011e16fc45088a317c2034c06e8511110a235404d85e881bb3694652813b01b9026e0e788851106026c10485c30e4a327c1fa40ef8bca22042f440d3898215ac50f8ca50c0a056c0d88297041102860ef804d107a2c3c6a88b0b1a362c5c63d89e301562c3461a8bd5176a12b419e918d11c2237c42d80a101a6144422680ef045e004c457826901f603cc68f872b1a4503be42d833d1a4e2d2c06280ed030a049406ec46b01b7122c6f540d3897613042b58d271696031407680fb01e606149568ca5024a09a42b182910c4d03160078dc7000e22d2050c1df095a0cf4470885b08ca144404380490b7e130405040b5801e077c08481a3095a0cf423288df0a22021c024808f0b7e229425b84c1180a028605a80f30695027604e80a119e2003c02684c50cca2c5c63d865918ee0472050c00f009a00e42568e3114a6316c33282e2813b015c007804d051e027403dc65914a6316c3324063801e13bc3a1893522ca0e643b78c070d261a44775404d8216003c031804d126a149c6f6944909d101a600784f6809b0134028c00f09de1d0c49a91650ede199c2ec86550d261a445b488c4809b003c49a90c903be01340188051107a2c345858b0f17aa346c6a885bf0826018c0508145067a122c23585e901e6257c5fb824115c61942029c00f298501460ef8053107a2c5c58580ab1402346c0318949001e01340a2848b0062119c6428051126a1dbc387902f02b618fc31386570cde15742d2806d07663e9c7aa4063801e24d4a614053801e084a028c00f126a40ea026c00f126a013439f876d0df606e40078827126a1cfc3b7876d180e1a3c091810b029a37b4271891106c651fa026c00f126a1cfc3b6876f009a199c01880510d6a19f4347812300a60f54a344053801e023423381df108a1bfc58782eb05da0ba46a88e7f236a458c2cb4051801e24d439f8d72809b003c3338107079a1764849403b936a181422b40218ab615b417d4013894641da007c00f0076014401088110e3a01a4029804d098e118c009811501fa0dcc1bb8345058a018c56e8b3d16ce1d5c4518e4b0d9a03e2031ca0112de0ca41c6806d024a01da010c05300c6055c007803b00d2013402884c708c602348f88e1b154632bc2c1854514a21c644fd802080c7018c029802e80d3013401d849d001e1c0c0284053809a003c231837d00a3018c029805100d2) (ReplayFast.packedGroup 6 0x31046a88e7f18b61b9c6618057165602347eb91b48013000c0008009100604540e2400980060422002c00f09762d1c2b5885b1f722382001c00f0002000c002893502d6014a002c01d001e000c233800100221cfc002801322a2294473f804313f632146208a4f17aa2ed452684c50ffa1fc425184a9095a24b417e8047143e28646938a6d004a2c94687856f09260024327864d110e154444d878b083900260078acd19ca119c02480811786002409c873080933114a734047801e131420c81cf05d213fc4c188b91779010e00786cd067a24b49d8401d801e000c233800522a229444fd8c8514a6316c6208a4d19ca293c5da800100221cfc00984c50fee1ff4373822914da2b3400c856f003a02045e18009027209ac2ad8730803b119c6428019222231141d980c304dd001600780010006004439f87f1000a12dc00ac0f50c8a049c00d80430ba100160008003002203d423387f118ee294462089fb024e001400a84a309520ca419382c50f42011c3858cbd0039001600780010fe203d4091855d08ce049c00a832705ce35841ab8005003b05ec066401580da023400e401188ce200c3fa87fb002a128c2548011098215ac5d98a0519860d3c24986e7161a2c5c5858bd501562804012802100921674130806b1549012617d839f0c2a3ecc29780750121009612e801900ea1f0a008c23718ee124c0e38a4f149a29445da8ce5188227ec00840158ff61fd4401846729d2293c5268a5114a62ed46728c4113f6316c37385e7108e330c008856b033a00541328289041100562d1801900ea0052008c467002200640128bc3045a468c2b39372804b02040cd832712264b6200cc0fb01810046233814100ea073462283b326da0a8a001c00f00021fc40018011126a06e2008c00f00061cfc00880130031007600780010fe203dc54440198252064a009c00f098a53945298c5b14a239fc6208a4d19ca00043fb87fd08ca1fc4114818b108e228c450892d092621e45578a651b32247c5928b19117202a427f80250832044c34088868023000c00c4005801e11942888a511aa239fc2c788a10a5a1e7440984411929000e0078001100613c40088003001e0072001c46500021fd44018013094612a4024849300aa13042b5804b108e2814001800501e604ec585834f012101562ca884680931fec3fa88031426330c56181e31b4a15ac50180f3045a04ec2a081cf069e5402009c01108ca00043fd8c950926071c6618517163a293c5288bb51882354473f918f0826228c5e180f3045a01bc07182648023119400081df067a12b4008885717b5004602480af095a0cf40ef846510060eec3fd87f51426330c5328a61168e2794008856b0a22293c5268bb517aa30d4672918d11be015400980c480ab03b407d80770a7a04941fa861120490046256833d08ca0fcc42d819d037e23840828b5900220b442044049895a0cf40ef846517b6215c42d8a13198615ac04d804901e60092027c461011a077c4238b17140234a2026cc450196009a021c00f1052512a00ac26905120812006c00f05ae0b6416a8105105e378a000c00101fa003c0068743008624b41cc800f009a019c00a800d0e86010c496809c801b000407e800d009e019a021c00101fa003c006807f00861d0c02680150002019c0478055014e2df472a815d01aa05a44064067824e000201cc00f0e86019c09580931dc900560078015003b24b40078d73092e40ea00ac00f009a003400a86af015a00743a1876b00720752033c12f02620b040f2818c807302b40c4401d801e0134000800d002a01ec08e89310cca2c5c63d8088802b003c026800d08c601fc02189071262077c3328b0d162e2c2c5ea8a0112de31ec68d8015022a00742878039024a0dfc088806d0dfd00e6007807f0086241c498804d001a005408a8665162e31ec2318b0d17aa28044b78b0b1a36007428784b7012a12e40338c3503be1d0c4a48038812b003c09785ff005305ec088401d801e005464289071262077c02684a509560254050811100da05ec7d38443065202fc1218cbb04fe2f0c366801d059600a2050c00f009a04940968315002232ec5308a6d159a2f0c2a086230c4a19fc2b887350d6e1dcc326853d07e9025600789070e8604bc088817b0bfe090c9c1891b04fe304c34e8a88802b003c3a184fd01e2005415f824302f5010e006804d0002010c044d151024d01fe026800d000201ee2568e310087294c62d866501f900e6a4b876b0cfa1b3474088df11c218943608dea802b003c3a18111058225247a581f3292d00360948001801e013400a892d1262000400680390086023c0a14055801e0bbc0d9812c8087003c00a8931009a00e4006892d03be20f458b80ab0002003c3a180f109fa0b040e582bf197a079485380e50256022201cc00100e500d605e8160801b010c000c00f002a24b449881df009a0004262800d107a2c5c5858b0f12de31ec68d8e7f29ca00d4231850f094a12ac0a5814508d633f4245831522a6269201ac00f009a00544988001098a24b40ef883d162e31eca72811712de052c0a28e5119fa02d417380d2801b003c00a8931009a00042628035125a199458b8c7b29ca02b402a4001801e0054498804d000200d401c800d125900060078035012a00e400a8931125a00040264035801e))) (q (q (ReplayFast.packedGroup 6 0x1c08581150006074c0a48e35025900560078003000e13bc00a83d524310056000849d0ec22b5c62d8d71001e000400a801308ce12743b08ad51cfe228c0038ad718b652bc5698bd5176a000c27780f1061e077c5f08859107a330c8b98a13139205ec530807701da08541cf80210a82008c29e40158002001c009849d0ec22b5c62d94af1b022b4c5ea8003011a38bc0258e49004e1a6c078830f0b8604340ef80ed05f5004608d8000800f000c00a812f000e0454019802f0d9a05c412180290002003c003811500060054019802f0a8a160c009801d08c2004432f854f0ebd00ce09780fd03a500be0008013002a000c0038461007632d425b8094803b003c003811500060054097874b09fa20cc09381831ace385402d843f061207da00ac003008a0054017826300650056000801500261184046801d041e39a44df8c410802360456a869b004e38bc30185cd163d00760008007022a00540cc83ff1a9a1b348f8847f00390116000800f000e045400a8003002613f40788127008a01dc21b858b1046385402d8de4803b0004009808d08c20072022c00f000613f408a8003002603c4093807702f6025c1ab824302f900763b08add15ae02ac63d8d81041a0074212851480770004009865f0ec10076009808d000e1184001803b143d00560008015000e007436684cd0083003c4958084803b00040078003000e00540178013011a11845bd87611d0a2b7456b8ad5084e02ac6c08e7f041e39242cc88a3080e45348da40158a1a0002003c007003a12b400a800f29790056000800f093a1d8456b8c5b15ba31ec00e84a90946000c003874b008213f44198014800f003c00380fd003a12b484640078002127400984610ec2402c65a8ad315ba2b5c32f84a309522f540558c5b19221b9c0598425041a08240408075033e09740038a650ef2296c4af853d023d010692683f8806700042328003096a1d7c29285cd0bce1c5c3288b17161e26dc0558c7b1cfe493428a84b908e10076000849d1d360002009c0730007000400e8033001e0004001801d0026011c02281ad008213b4210804e8083003c000801d08ce000c0098047093a1d8456a8e7f1146215402281ad0e3e3a0c43c8add0156010456b8c5b1ab624bc0248081009a1fc46cc874f0ca605dc477404d801e000438f8047125e056c41e8bc3038e23bc3d188810c3e03ac0bb40498002003c00e84670026000c0238045035a1c7c7418879093a1d8456e80ab00822b5c62d8d5b15a624bc8c08fd7041e0ecc622819b06ca253402487f10ff6248444388a5164a2aa45144049907a187c24984410f46363a023c00f125e042c08a852713f213a4205840d00c10116000801d011a119c001849d009a1d8456e8ad715aa02ac6c08e7f2302165c34d88a111461e8c06e8044802700742338047022a004c024805100a700042628da1046e32bc42885830a8a124c38d94f480a3060c0d4817a80270004023801d08ce000c958808d029e12ec2608012809f532c000404b800212743b08c2d02d62112024c001008e007423080030e3e40cc5db8add15ae12ec26080ab18f6356c62d804129d21b9c6488c0f07fe082410781d105260204024884302b607c2024c7f51426363c0648bc2808f000400e8461093a368465a900b0ec2049c25d84c109522b5c32f8c5b03261b9c64880b2808b003c233848e808301d478c400380020074001803381fa48dc678401d803a00cc03440399142228c3d18b1f0a56163a019c001003a00b426284650066045401c91f129ca32bc2c1854514a61c6c55280708073003c04c4033801e00b400e94230002131424e86330ec236842518ad70dda396462d9040803b00042668033001e00b4001801d17de10aa00ec00108ca13343b08ad51cfe2f8456b8d5b15ba278c2628b7b095612940a2871f0c7e41445c681cf1a4e1de4451880f01b5000e0228001801e000c00089312701000e00780030002007440180410fe2011c0978a890e8600c40248039095a2df408a8163292d0126068805e8073011c000801d1006000c018807308c601040ef884700722c5c25b92e8808f000c0238041801e0102023c1df0006000400e8803029604a40188463098a211c58b8b0f140231ec73f850f094a12ac5f087f71a1e3ff44f58017864e0c8400b82d2800b1fd46618004808324b4020401994ca2c64a5288a30032011c4338ba50a56163c30683ea808f0f8c20292d90641010e3c2856b0a2900967198c49016d00760018009824e068a001c003001201440314009801e000c0008009100611943f88151025e2a243a1855d025e01cc00885750af20634088817b01ce5382008c08d0b2e29ec6a880ab14022c3c2c288468013000c067800f00061d0c27e80f1057e00043f8805d024e45cc9798d7a8007003c00087f10006002449a805310061cfc7cf876d101a1a44347861d042e247a004c00f001200748a88a511aa227ec62080010fee00442328003004a4154496800f22a2294473f89fb188213143fb87fd08ca2f8459388a31142343c557885913d626ac592851d010206c416982091e1207444434025811a1a6c28e401d8022000c04540118012004463b84bb1c9a53a4000880308ca000c08a812700ae013c0468013981e0ffc2008e688023003c00087fb100600242328a5114a6) (ReplayFast.packedGroup 5 0x31ec00281af000e38cc001800f104603f400680111fee13cc1aa837725920632008c0030265001600180070002001424e86cd002602b408a81711a9a08ac0d980150e3e0024a0589df19ca316c56883b90bcd0026093810500ed00160018013015a0014008800916ba008a008c001000e004c00480111ae22c5c58a8c7b1896493425a81c08023000c0078001015a13f4078815f024e007c0ac80d90e1e43cc12687f11f61002600e8ad718b635c40018008800b000c0038001001e001400c8013015a031c4018665162e00942318b0f1cfe28045f088a300222c9c45088590e221c5c01040258006045409480368033035c00e4005800600040038013015a12b400280190eba12d4387801f02de471a00fc00f000613f4078815f024e056401a82c08033001c0ef801315ba2b5c63d8c5b1c6636a4001800f025202b427e80f1010500160ef801d15ae316c41e8007000212b40ef801d15a630d4470885b01622b7463d8bb510761fec3fa80050ef2144422687871a4d004e00c8025002a04547508012802b000c0db8014802700040038029100621145878e7f004a006403984631142425c08a8b151896354458b896f14021d5c38787110e2e007c0098493088200ac0928315005e0bb401c8405064100be007863c8057000c007816727723a246a64013800e000400780291006211458a8c4b0eae1c5c3888b0f1cfe118c45090971aa252945858d1b161a2f5403c80130a5614b412085b1154a2c7c09e8623165a0f8c2b08886803f001c00080291006211458a8c4b0eae1c5c3888b0f1aa2009403994a508c639fc5858d1b162e28045868bd503be2c9c7e88be1010e004c425801f048216c44f3813d0c460b4c2c683288053000c00c802501e20602013c76100010096000800300321c7c3af811515ae03a40c740198002000c24e876115ae316c00c81431ae2049a00cc001093a1d8456b8c5b1ae2001c000871f093a1d8456b8c5b15aa39fc6c08add14022b4c5ea8127004a009c2498441005a118c8798c910032179a013c001093a31d2012c0010006001c38f849d0ec22b5c62d8add18f6278c5698c3517aa009425681df022e02c441e87fb0fea001401f851100ee113409284748047000c0c38023002a3952011c003036e194c0c38e8901a90076a398000802b000c00781b3267204b49dc40138b1e182c1fa40078062000e0078001000600543a5800709de04bc1608013035a042c046801d022a01f403b892f0a3e016405c8435005601940fb401d801e00040098467000600543a5800709de04bc16081cb093a32fa00ac015003900863288aa513d62cb48a08016803b)) (q (ReplayFast.packedGroup 4 0xe001800500bd006e002801a80db000c0028502801f003c002881280d7000c814406980063632033c00305510196001818680c700140c140618006484a02ec00302f10006358800080b7000c0b64059800a4e0a02bc003000a055a02ad24d000d0146007924a809f00140aa404da2a2001a025c00f000a20ca024c00317f9011e00780050e950116002800f1acd010600784fc807f003c27a403b801e13ea01cc005025d00de001812a806b000c72a4033800a1922018c00f000a209a017c003022d00ae00280f48053128c00340258972001a011c0030365008600181e6803b118c0034019899a0002009c49d000100462898006801b1454003400b898a001a004c003013d0016000800500121b34266849d008100260018005001203f40a14009800e003c002801d15ba31ec00881150012454404c80070006000400e8add13c61c7ca05822b0cb500260078001000e000c0088115003a2b5473f871f000a208c0068463114221e484c800b02560022005c0030002003c91b800b021e52b48c98ed4801b000c08b80fd022a01dc00680bb02fd0046007800501fa423400080070e3e007456e89e3002213148d18ad71ab6051431f90e118f625bc5698c35095a02c42888459089a36945028cd906a6203c1c887a70c4d0046007801d15ba) (q (ReplayFast.packedGroup 3 0x2c00180410096011c093801f003600da001c00b000a000600a811500060034007803b007e0144035827900ce090c0248035081600043478375008e00e41b180310fb600ca007c00d022a00540238039057e018403682c1048a00841f8806b05be19bc01e400d822a011c01b824300d20162002c057004e2b7456b8c7b18b6001402a83f9004a00a4008400b8016015c0138ad718b62b74015802d0dce211c4228441001e1e84051801d18f62804002804313ce005a005c00b004e2b7456b8c7b18b60134017812900ae0154008800d088e3d241fc8029022a01740278076800f014c00340438086001a002c785000d) (ReplayFast.packedGroup 2 0xa002c00080370006011c121805a8007002c000802f003a00240278057000e028a000c0030016003403280010089003600580050022003c08a800d009d0046005811500c5003e0058057022a01dc094801d000d00360118d4c80070064001400b8026000a002c6cd0007))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok700462 : (runProg 6 (evenMask 217) (s700462,get4 s700462 0) p700462).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1460 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2085 := (m.upC 40 0 [41, 42] (by decide))
  have Z2086 := (m.upC 40 0 [41, 44] (by decide))
  have Z2090 := (m.upC 40 0 [42, 44] (by decide))
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2101 := (m.upC 40 1 [41, 42] (by decide))
  have Z2116 := (m.lowC 40 1 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2123 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2127 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2146 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2149 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2288 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3915 := (m.filledC 61 (by decide))
  have Z3916 := (m.filledC 62 (by decide))
  intro h16 h22 h24 h40 h44 h52 h60 h64 h80 h94 h104 h109 h116 h118
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := Z1254
  have u89 := Z1255
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u124 := (R u60 Z3052 60)
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u86 := (R Z3902 u22 22)
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s700462 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2796,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z573,Z3515,Z573,Z573⟩,(R u25 Z1295 25),(R (R Z1973 u104 104) u118 118)⟩,⟨⟨Z155,(R u60 Z3007 60),Z155,Z155⟩,⟨(R Z722 u94 94),Z3666,(R Z722 u94 94),(R Z722 u94 94)⟩,(R u25 Z1452 25),(R u41 Z2182 41)⟩,⟨⟨(R Z272 u22 22),Z3229,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z962 u17 17),Z3813,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1601,Z2374⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3361,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1166,Z3915,Z1166,Z1166⟩,Z1808,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2821,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z613 u80 80),Z3561,(R Z613 u80 80),(R Z613 u80 80)⟩,(R u25 Z1345 25),(R Z1999 u40 40)⟩,⟨⟨Z179,(R (R u60 (R (R Z3077 u44 44) u52 52) 60) u64 64),Z179,Z179⟩,⟨(R Z748 u16 16),Z3701,(R Z748 u16 16),(R Z748 u16 16)⟩,(R Z1497 u94 94),Z2221⟩,⟨⟨(R u86 Z293 86),Z3259,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R (R Z1011 u24 24) u52 52),Z3849,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,(R Z1654 u94 94),Z2392⟩,⟨⟨Z474,Z3412,Z474,Z474⟩,Z1187,(R (R Z1865 u104 104) u116 116),(R u49 Z2588 49)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z2863 u24 24) u40 40) u52 52),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z644 u9 9),Z3608,(R Z644 u9 9),(R Z644 u9 9)⟩,(R u89 Z1382 89),(R Z2025 u104 104)⟩,⟨⟨(R u1 Z195 1),(R (R Z3156 u109 109) u121 121),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z775 u80 80),Z3739,(R Z775 u80 80),(R Z775 u80 80)⟩,Z1559,(R u41 Z2288 41)⟩,⟨⟨Z318,(R Z3312 u124 124),Z318,Z318⟩,⟨(R Z1040 u116 116),Z3867,(R Z1040 u116 116),(R Z1040 u116 116)⟩,Z1749,Z2417⟩,⟨⟨Z503,Z3437,Z503,Z503⟩,(R u86 Z1231 86),(R Z1894 u33 33),(R u49 Z2688 49)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u60 Z2962 60),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z690,Z3639,Z690,Z690⟩,Z1411,(R u41 Z2126 41)⟩,⟨⟨(R u65 Z232 65),(R Z3184 u64 64),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u86 Z927 86),Z3767,(R u86 Z927 86),(R u86 Z927 86)⟩,Z1582,Z2343⟩,⟨⟨Z342,Z3328,Z342,Z342⟩,⟨Z1082,Z3883,Z1082,Z1082⟩,Z1771,(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64)⟩,⟨⟨(R Z536 u9 9),Z3465,(R Z536 u9 9),(R Z536 u9 9)⟩,Z1252,Z1941,Z2737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2803,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z588 u16 16) u44 44),Z3525,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,Z1314,Z1977⟩,⟨⟨Z159,Z3042,Z159,Z159⟩,⟨Z736,Z3672,Z736,Z736⟩,(R u25 Z1459 25),(R u41 Z2186 41)⟩,⟨⟨(R u86 Z281 86),(R Z3233 u64 64),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z970,Z3823,Z970,Z970⟩,Z1606,(R Z2378 u109 109)⟩,⟨⟨Z385,Z3378,Z385,Z385⟩,(R Z1170 u24 24),(R Z1817 u97 97),(R u49 Z2529 49)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2828,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z617 u80 80),Z3572,(R Z617 u80 80),(R Z617 u80 80)⟩,(R u25 Z1355 25),Z2003⟩,⟨⟨Z183,Z3108,Z183,Z183⟩,⟨Z762,Z3708,Z762,Z762⟩,Z1512,Z2260⟩,⟨⟨Z303,Z3263,Z303,Z303⟩,⟨(R (R Z1015 u24 24) u52 52),Z3854,(R (R Z1015 u24 24) u52 52),(R (R Z1015 u24 24) u52 52)⟩,Z1712,Z2399⟩,⟨⟨Z478,Z3418,Z478,Z478⟩,Z1191,(R (R Z1870 u104 104) u116 116),(R Z2600 u52 52)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2875,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z658,Z3612,Z658,Z658⟩,Z1399,Z2029⟩,⟨⟨(R u1 Z205 1),Z3165,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z898,Z3752,Z898,Z898⟩,Z1563,(R u41 Z2295 41)⟩,⟨⟨Z326,(R Z3316 u124 124),Z326,Z326⟩,⟨Z1057,Z3871,Z1057,Z1057⟩,Z1753,Z2427⟩,⟨⟨(R Z510 u73 73),Z3446,(R Z510 u73 73),(R Z510 u73 73)⟩,Z1235,Z1901,(R u49 Z2698 49)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2989,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z694 u16 16),Z3645,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1425,(R u105 Z2145 105)⟩,⟨⟨(R u65 Z239 65),(R Z3207 u94 94),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z941,Z3774,Z941,Z941⟩,Z1586,Z2347⟩,⟨⟨Z346,Z3334,Z346,Z346⟩,⟨(R u86 Z1127 86),Z3893,(R u86 Z1127 86),(R u86 Z1127 86)⟩,Z1782,(R Z2482 u104 104)⟩,⟨⟨Z545,Z3495,Z545,Z545⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R Z1945 u40 40),Z2748⟩⟩⟩,⟨⟨⟨⟨Z35,Z2807,Z35,Z35⟩,⟨Z593,Z3540,Z593,Z593⟩,(R u89 Z1322 89),Z1991⟩,⟨⟨Z165,(R (R Z3047 u121 121) u124 124),Z165,Z165⟩,⟨Z740,Z3679,Z740,Z740⟩,(R u25 Z1466 25),(R u105 Z2199 105)⟩,⟨⟨(R u86 Z285 86),Z3238,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z980,Z3829,Z980,Z980⟩,(R (R Z1629 u16 16) u64 64),Z2384⟩,⟨⟨(R Z402 u104 104),Z3388,(R Z402 u104 104),(R Z402 u104 104)⟩,Z1174,(R (R Z1840 u40 40) u44 44),(R Z2548 u52 52)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2832,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z622,Z3589,Z622,Z622⟩,(R u89 Z1368 89),Z2017⟩,⟨⟨Z187,Z3119,Z187,Z187⟩,⟨Z766,Z3715,Z766,Z766⟩,(R Z1521 u22 22),(R Z2270 u124 124)⟩,⟨⟨Z307,Z3298,Z307,Z307⟩,⟨Z1020,Z3858,Z1020,Z1020⟩,Z1726,Z2403⟩,⟨⟨(R Z484 u9 9),Z3425,(R Z484 u9 9),(R Z484 u9 9)⟩,Z1196,Z1875,(R u113 Z2615 113)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z2891 u104 104) u116 116),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z671,Z3616,Z671,Z671⟩,(R u60 Z1403 60),(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨(R u1 Z212 1),Z3175,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R Z906 u17 17) u22 22),Z3758,(R (R Z906 u17 17) u22 22),(R (R Z906 u17 17) u22 22)⟩,Z1570,Z2332⟩,⟨⟨Z331,Z3320,Z331,Z331⟩,⟨(R (R Z1065 u17 17) u22 22),Z3875,(R (R Z1065 u17 17) u22 22),(R (R Z1065 u17 17) u22 22)⟩,Z1757,(R Z2431 u109 109)⟩,⟨⟨Z519,Z3454,Z519,Z519⟩,(R u86 Z1240 86),(R (R Z1922 u97 97) u109 109),(R u113 Z2718 113)⟩⟩,⟨⟨⟨Z147,(R (R Z2993 u121 121) u124 124),Z147,Z147⟩,⟨Z702,Z3652,Z702,Z702⟩,Z1432,(R u105 Z2149 105)⟩,⟨⟨Z251,Z3211,Z251,Z251⟩,⟨Z945,Z3784,Z945,Z945⟩,Z1593,Z2366⟩,⟨⟨Z350,Z3340,Z350,Z350⟩,⟨(R (R u86 Z1144 86) u118 118),Z3901,(R (R u86 Z1144 86) u118 118),(R (R u86 Z1144 86) u118 118)⟩,(R Z1789 u33 33),(R (R Z2487 u80 80) u104 104)⟩,⟨⟨Z555,Z3501,Z555,Z555⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z1949,Z2787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z2817,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z600,Z3555,Z600,Z600⟩,Z1341,Z1995⟩,⟨⟨Z175,(R (R u60 (R (R Z3073 u44 44) u52 52) 60) u64 64),Z175,Z175⟩,⟨Z744,Z3686,Z744,Z744⟩,(R u89 Z1486 89),(R u105 Z2209 105)⟩,⟨⟨(R u86 Z289 86),Z3245,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R Z986 u81 81),Z3842,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1639,Z2388⟩,⟨⟨Z459,Z3394,Z459,Z459⟩,Z1180,(R (R (R Z1844 u40 40) u44 44) u52 52),(R (R Z2574 u116 116) u118 118)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2839,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z633,Z3598,Z633,Z633⟩,(R u89 Z1378 89),Z2021⟩,⟨⟨Z191,Z3135,Z191,Z191⟩,⟨(R Z771 u80 80),Z3724,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1555,(R u41 Z2281 41)⟩,⟨⟨Z314,Z3305,Z314,Z314⟩,⟨Z1029,Z3862,Z1029,Z1029⟩,Z1731,Z2413⟩,⟨⟨Z499,Z3432,Z499,Z499⟩,Z1200,Z1885,Z2681⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u60 Z2958 60),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z680,Z3620,Z680,Z680⟩,(R u60 Z1407 60),(R u41 Z2122 41)⟩,⟨⟨(R u65 Z225 65),(R Z3179 u64 64),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u86 Z922 86),Z3762,(R u86 Z922 86),(R u86 Z922 86)⟩,Z1575,Z2339⟩,⟨⟨Z335,Z3324,Z335,Z335⟩,⟨(R u86 Z1072 86),Z3879,(R u86 Z1072 86),(R u86 Z1072 86)⟩,(R Z1762 u97 97),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩,⟨⟨Z529,Z3460,Z529,Z529⟩,Z1244,Z1930,(R u113 Z2725 113)⟩⟩,⟨⟨⟨Z151,Z2999,Z151,Z151⟩,⟨(R (R Z718 u80 80) u94 94),Z3658,(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,(R Z1443 u124 124),(R u105 Z2153 105)⟩,⟨⟨Z262,Z3225,Z262,Z262⟩,⟨Z955,Z3803,Z955,Z955⟩,Z1597,Z2370⟩,⟨⟨Z354,Z3347,Z354,Z354⟩,⟨Z1148,Z3908,Z1148,Z1148⟩,Z1798,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩,⟨⟨(R Z564 u73 73),Z3508,(R Z564 u73 73),(R Z564 u73 73)⟩,(R u25 Z1291 25),Z1959,Z2792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2797,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z579,Z3521,Z579,Z579⟩,(R u25 Z1296 25),(R (R Z1974 u104 104) u118 118)⟩,⟨⟨Z156,(R u60 Z3008 60),Z156,Z156⟩,⟨(R (R Z723 u80 80) u94 94),Z3668,(R (R Z723 u80 80) u94 94),(R (R Z723 u80 80) u94 94)⟩,(R u25 Z1453 25),(R u41 Z2183 41)⟩,⟨⟨Z275,Z3230,Z275,Z275⟩,⟨Z967,Z3814,Z967,Z967⟩,Z1602,Z2375⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3366,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1167,Z3916,Z1167,Z1167⟩,Z1809,Z2522⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2822,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z614 u80 80),Z3564,(R Z614 u80 80),(R Z614 u80 80)⟩,(R u25 Z1352 25),(R Z2000 u40 40)⟩,⟨⟨Z180,(R (R u60 (R (R Z3078 u44 44) u52 52) 60) u64 64),Z180,Z180⟩,⟨(R Z749 u16 16),Z3703,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1503,Z2254⟩,⟨⟨Z295,Z3260,Z295,Z295⟩,⟨(R (R Z1012 u24 24) u52 52),Z3850,(R (R Z1012 u24 24) u52 52),(R (R Z1012 u24 24) u52 52)⟩,(R (R Z1655 u80 80) u94 94),Z2396⟩,⟨⟨Z475,Z3413,Z475,Z475⟩,Z1188,(R (R Z1867 u104 104) u116 116),(R u49 Z2589 49)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z2864 u24 24) u40 40) u64 64),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z646,Z3609,Z646,Z646⟩,(R u89 Z1383 89),(R Z2026 u104 104)⟩,⟨⟨(R u1 Z199 1),(R (R Z3157 u109 109) u121 121),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z776,Z3741,Z776,Z776⟩,Z1560,(R u41 Z2289 41)⟩,⟨⟨Z319,(R Z3313 u124 124),Z319,Z319⟩,⟨(R Z1041 u116 116),Z3868,(R Z1041 u116 116),(R Z1041 u116 116)⟩,Z1750,Z2418⟩,⟨⟨Z504,Z3439,Z504,Z504⟩,Z1232,(R Z1896 u33 33),(R u49 Z2692 49)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2963,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z691,Z3641,Z691,Z691⟩,(R u60 Z1412 60),(R u41 Z2127 41)⟩,⟨⟨(R u65 Z233 65),Z3187,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u86 Z928 86),Z3769,(R u86 Z928 86),(R u86 Z928 86)⟩,Z1583,Z2344⟩,⟨⟨Z343,Z3331,Z343,Z343⟩,⟨(R Z1094 u81 81),Z3884,(R Z1094 u81 81),(R Z1094 u81 81)⟩,Z1772,Z2464⟩,⟨⟨(R Z538 u9 9),Z3467,(R Z538 u9 9),(R Z538 u9 9)⟩,(R u25 Z1256 25),Z1942,Z2742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2804,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z589 u44 44),Z3536,(R Z589 u44 44),(R Z589 u44 44)⟩,(R u89 Z1316 89),Z1988⟩,⟨⟨Z160,Z3043,Z160,Z160⟩,⟨Z737,Z3674,Z737,Z737⟩,(R u25 Z1460 25),(R Z2195 u44 44)⟩,⟨⟨Z282,(R Z3234 u64 64),Z282,Z282⟩,⟨Z971,Z3826,Z971,Z971⟩,Z1607,(R Z2379 u109 109)⟩,⟨⟨Z391,Z3380,Z391,Z391⟩,(R Z1171 u24 24),Z1818,(R u49 Z2530 49)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2829,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z618,Z3575,Z618,Z618⟩,(R u25 Z1356 25),Z2014⟩,⟨⟨Z184,Z3109,Z184,Z184⟩,⟨Z763,Z3710,Z763,Z763⟩,Z1513,Z2262⟩,⟨⟨Z304,Z3292,Z304,Z304⟩,⟨Z1016,Z3855,Z1016,Z1016⟩,Z1723,Z2400⟩,⟨⟨(R Z480 u9 9),Z3420,(R Z480 u9 9),(R Z480 u9 9)⟩,Z1192,Z1871,(R u113 Z2612 113)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z2887 u104 104) u116 116) u118 118),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z666 u73 73) u109 109),Z3613,(R (R Z666 u73 73) u109 109),(R (R Z666 u73 73) u109 109)⟩,Z1400,(R u41 Z2085 41)⟩,⟨⟨(R u1 Z206 1),Z3166,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z899,Z3753,Z899,Z899⟩,Z1567,Z2300⟩,⟨⟨Z328,Z3317,Z328,Z328⟩,⟨Z1058,Z3872,Z1058,Z1058⟩,Z1754,Z2428⟩,⟨⟨Z512,Z3447,Z512,Z512⟩,Z1236,Z1907,(R u49 Z2699 49)⟩⟩,⟨⟨⟨Z139,Z2990,Z139,Z139⟩,⟨(R Z695 u16 16),Z3647,(R Z695 u16 16),(R Z695 u16 16)⟩,Z1426,(R u105 Z2146 105)⟩,⟨⟨Z244,(R (R Z3208 u94 94) u118 118),Z244,Z244⟩,⟨Z942,Z3776,Z942,Z942⟩,Z1587,Z2348⟩,⟨⟨Z347,Z3335,Z347,Z347⟩,⟨(R u86 Z1133 86),Z3896,(R u86 Z1133 86),(R u86 Z1133 86)⟩,Z1783,(R (R Z2483 u80 80) u104 104)⟩,⟨⟨Z546,Z3496,Z546,Z546⟩,(R u89 Z1272 89),(R Z1946 u40 40),Z2751⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z2813,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z594,Z3542,Z594,Z594⟩,(R u89 Z1323 89),Z1992⟩,⟨⟨Z172,(R (R Z3048 u121 121) u124 124),Z172,Z172⟩,⟨Z741,Z3680,Z741,Z741⟩,Z1471,(R u105 Z2200 105)⟩,⟨⟨Z286,Z3239,Z286,Z286⟩,⟨Z981,Z3830,Z981,Z981⟩,(R (R (R Z1630 u16 16) u24 24) u64 64),Z2385⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z3390,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,Z1176,(R (R Z1841 u40 40) u52 52),(R u113 Z2556 113)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2833,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z627,Z3591,Z627,Z627⟩,(R u89 Z1369 89),Z2018⟩,⟨⟨Z188,(R Z3130 u57 57),Z188,Z188⟩,⟨Z767,Z3716,Z767,Z767⟩,(R Z1522 u22 22),(R Z2272 u124 124)⟩,⟨⟨Z308,Z3299,Z308,Z308⟩,⟨Z1023,Z3859,Z1023,Z1023⟩,Z1727,Z2404⟩,⟨⟨Z496,Z3427,Z496,Z496⟩,Z1197,Z1879,(R u113 Z2616 113)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z2892 u104 104) u116 116) u118 118),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z676,Z3617,Z676,Z676⟩,(R u60 Z1404 60),(R u105 Z2101 105)⟩,⟨⟨(R u1 Z213 1),Z3176,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z908 u17 17) u22 22),Z3759,(R (R Z908 u17 17) u22 22),(R (R Z908 u17 17) u22 22)⟩,Z1571,Z2333⟩,⟨⟨Z332,Z3321,Z332,Z332⟩,⟨(R (R Z1067 u17 17) u22 22),Z3876,(R (R Z1067 u17 17) u22 22),(R (R Z1067 u17 17) u22 22)⟩,Z1758,(R Z2434 u109 109)⟩,⟨⟨Z520,Z3455,Z520,Z520⟩,(R u86 Z1241 86),(R (R Z1923 u97 97) u109 109),(R u113 Z2719 113)⟩⟩,⟨⟨⟨Z148,(R (R Z2994 u121 121) u124 124),Z148,Z148⟩,⟨Z704,Z3653,Z704,Z704⟩,Z1434,(R u105 Z2150 105)⟩,⟨⟨Z256,Z3222,Z256,Z256⟩,⟨Z946,Z3787,Z946,Z946⟩,Z1594,Z2367⟩,⟨⟨Z351,Z3341,Z351,Z351⟩,⟨(R (R (R u86 Z1145 86) u94 94) u118 118),Z3903,(R (R (R u86 Z1145 86) u94 94) u118 118),(R (R (R u86 Z1145 86) u94 94) u118 118)⟩,(R Z1791 u33 33),(R u49 Z2490 49)⟩,⟨⟨Z556,Z3503,Z556,Z556⟩,Z1288,(R Z1950 u40 40),Z2789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z2818,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z601,Z3557,Z601,Z601⟩,(R u25 Z1342 25),Z1996⟩,⟨⟨Z176,(R (R u60 (R Z3074 u52 52) 60) u64 64),Z176,Z176⟩,⟨(R Z745 u16 16),Z3688,(R Z745 u16 16),(R Z745 u16 16)⟩,(R u89 Z1490 89),(R u105 Z2210 105)⟩,⟨⟨(R u86 Z290 86),Z3246,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R Z988 u81 81),Z3843,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1641,Z2389⟩,⟨⟨Z470,Z3395,Z470,Z470⟩,Z1183,Z1846,Z2575⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2840,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z634,Z3601,Z634,Z634⟩,(R u89 Z1379 89),Z2022⟩,⟨⟨Z192,Z3146,Z192,Z192⟩,⟨(R Z772 u80 80),Z3733,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1556,(R u41 Z2282 41)⟩,⟨⟨Z315,Z3306,Z315,Z315⟩,⟨Z1036,Z3863,Z1036,Z1036⟩,(R Z1735 u33 33),Z2414⟩,⟨⟨Z500,Z3433,Z500,Z500⟩,(R u86 Z1228 86),Z1886,(R u49 Z2682 49)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u60 Z2959 60),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z681,Z3632,Z681,Z681⟩,Z1408,(R u41 Z2123 41)⟩,⟨⟨(R u65 Z226 65),(R Z3180 u64 64),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z923,Z3763,Z923,Z923⟩,Z1576,Z2340⟩,⟨⟨Z336,Z3325,Z336,Z336⟩,⟨(R u86 Z1076 86),Z3880,(R u86 Z1076 86),(R u86 Z1076 86)⟩,(R Z1763 u97 97),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨⟨Z530,Z3462,Z530,Z530⟩,Z1245,Z1931,(R u113 Z2726 113)⟩⟩,⟨⟨⟨Z152,(R u60 Z3004 60),Z152,Z152⟩,⟨(R Z719 u80 80),Z3660,(R Z719 u80 80),(R Z719 u80 80)⟩,(R Z1444 u124 124),Z2169⟩,⟨⟨Z265,Z3226,Z265,Z265⟩,⟨Z956,Z3806,Z956,Z956⟩,Z1598,Z2371⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3351,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1159,Z3909,Z1159,Z1159⟩,Z1799,(R u113 Z2506 113)⟩,⟨⟨Z565,Z3510,Z565,Z565⟩,(R u25 Z1292 25),Z1968,Z2793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2801,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z586 u16 16),Z3522,(R Z586 u16 16),(R Z586 u16 16)⟩,(R u25 Z1297 25),(R Z1975 u118 118)⟩,⟨⟨Z157,(R u60 Z3009 60),Z157,Z157⟩,⟨Z724,Z3670,Z724,Z724⟩,(R u25 Z1454 25),(R u41 Z2184 41)⟩,⟨⟨(R u86 Z276 86),Z3231,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z968,Z3821,Z968,Z968⟩,Z1603,(R Z2376 u109 109)⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3372,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,Z1168,Z1810,(R u49 Z2527 49)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2823,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z615,Z3569,Z615,Z615⟩,(R u25 Z1353 25),(R Z2001 u40 40)⟩,⟨⟨Z181,Z3105,Z181,Z181⟩,⟨Z750,Z3704,Z750,Z750⟩,Z1504,Z2256⟩,⟨⟨Z300,Z3261,Z300,Z300⟩,⟨(R Z1013 u52 52),Z3852,(R Z1013 u52 52),(R Z1013 u52 52)⟩,(R (R Z1656 u80 80) u94 94),Z2397⟩,⟨⟨Z476,Z3415,Z476,Z476⟩,Z1189,(R Z1868 u116 116),(R u49 Z2590 49)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R (R Z2865 u24 24) u40 40) u52 52) u64 64),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z647,Z3610,Z647,Z647⟩,Z1392,(R Z2027 u104 104)⟩,⟨⟨(R u1 Z200 1),Z3158,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z883,Z3743,Z883,Z883⟩,Z1561,(R u41 Z2293 41)⟩,⟨⟨Z320,Z3314,Z320,Z320⟩,⟨Z1042,Z3869,Z1042,Z1042⟩,Z1751,Z2425⟩,⟨⟨Z505,Z3443,Z505,Z505⟩,Z1233,(R Z1897 u33 33),(R u49 Z2693 49)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2964,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z692 u16 16),Z3642,(R Z692 u16 16),(R Z692 u16 16)⟩,(R u60 Z1413 60),(R Z2143 u44 44)⟩,⟨⟨(R u65 Z237 65),Z3196,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z933 u81 81),Z3771,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1584,Z2345⟩,⟨⟨Z344,Z3332,Z344,Z344⟩,⟨(R u86 Z1122 86),Z3885,(R u86 Z1122 86),(R u86 Z1122 86)⟩,Z1774,Z2467⟩,⟨⟨Z543,Z3488,Z543,Z543⟩,(R u25 Z1257 25),Z1943,Z2745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2805,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z590 u16 16) u44 44),Z3538,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,(R u89 Z1317 89),Z1989⟩,⟨⟨Z161,Z3044,Z161,Z161⟩,⟨Z738,Z3675,Z738,Z738⟩,(R u25 Z1464 25),(R u105 Z2197 105)⟩,⟨⟨(R u86 Z283 86),(R Z3235 u64 64),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z972,Z3827,Z972,Z972⟩,(R (R Z1627 u16 16) u24 24),(R Z2380 u109 109)⟩,⟨⟨(R Z400 u80 80),Z3384,(R Z400 u80 80),(R Z400 u80 80)⟩,(R Z1172 u24 24),Z1822,(R u49 Z2531 49)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2830,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z620,Z3577,Z620,Z620⟩,(R u25 Z1357 25),Z2015⟩,⟨⟨Z185,Z3113,Z185,Z185⟩,⟨Z764,Z3712,Z764,Z764⟩,Z1516,Z2264⟩,⟨⟨Z305,Z3293,Z305,Z305⟩,⟨Z1017,Z3856,Z1017,Z1017⟩,Z1724,Z2401⟩,⟨⟨(R Z481 u9 9),Z3422,(R Z481 u9 9),(R Z481 u9 9)⟩,Z1193,Z1873,(R u113 Z2613 113)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z2889 u104 104) u116 116) u118 118),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z669 u73 73) u109 109),Z3614,(R (R Z669 u73 73) u109 109),(R (R Z669 u73 73) u109 109)⟩,(R u60 Z1401 60),(R u41 Z2086 41)⟩,⟨⟨(R u1 Z207 1),Z3167,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R Z904 u17 17) u22 22),Z3755,(R (R Z904 u17 17) u22 22),(R (R Z904 u17 17) u22 22)⟩,Z1568,Z2329⟩,⟨⟨Z329,Z3318,Z329,Z329⟩,⟨(R (R Z1063 u17 17) u22 22),Z3873,(R (R Z1063 u17 17) u22 22),(R (R Z1063 u17 17) u22 22)⟩,Z1755,(R Z2429 u109 109)⟩,⟨⟨Z517,Z3451,Z517,Z517⟩,(R u86 Z1238 86),Z1913,(R u49 Z2700 49)⟩⟩,⟨⟨⟨Z141,Z2991,Z141,Z141⟩,⟨Z696,Z3649,Z696,Z696⟩,Z1428,(R u105 Z2147 105)⟩,⟨⟨Z247,(R (R Z3209 u94 94) u118 118),Z247,Z247⟩,⟨Z943,Z3778,Z943,Z943⟩,Z1588,Z2349⟩,⟨⟨Z348,Z3337,Z348,Z348⟩,⟨(R (R u86 Z1142 86) u94 94),Z3897,(R (R u86 Z1142 86) u94 94),(R (R u86 Z1142 86) u94 94)⟩,(R Z1787 u33 33),(R (R Z2485 u80 80) u104 104)⟩,⟨⟨Z547,Z3498,Z547,Z547⟩,(R u89 Z1273 89),(R Z1947 u40 40),(R Z2757 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z2815,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z595,Z3543,Z595,Z595⟩,(R u89 Z1324 89),Z1993⟩,⟨⟨Z173,(R (R Z3049 u121 121) u124 124),Z173,Z173⟩,⟨Z742,Z3682,Z742,Z742⟩,(R u89 Z1484 89),(R u105 Z2207 105)⟩,⟨⟨(R u86 Z287 86),Z3240,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R Z983 u81 81),Z3831,(R Z983 u81 81),(R Z983 u81 81)⟩,(R (R (R Z1631 u16 16) u24 24) u64 64),Z2386⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z3392,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,Z1177,(R (R Z1842 u44 44) u52 52),(R u113 Z2557 113)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2834,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z628,Z3595,Z628,Z628⟩,(R u89 Z1370 89),Z2019⟩,⟨⟨Z189,(R Z3131 u57 57),Z189,Z189⟩,⟨Z768,Z3719,Z768,Z768⟩,(R Z1525 u22 22),(R Z2273 u124 124)⟩,⟨⟨Z309,Z3300,Z309,Z309⟩,⟨Z1026,Z3860,Z1026,Z1026⟩,Z1728,Z2405⟩,⟨⟨Z497,Z3428,Z497,Z497⟩,Z1198,Z1880,(R u113 Z2617 113)⟩⟩,⟨⟨⟨Z113,Z2946,Z113,Z113⟩,⟨Z677,Z3618,Z677,Z677⟩,Z1405,(R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u109 109) u121 121)⟩,⟨⟨Z218,Z3177,Z218,Z218⟩,⟨(R u86 Z920 86),Z3760,(R u86 Z920 86),(R u86 Z920 86)⟩,Z1572,Z2337⟩,⟨⟨Z333,Z3322,Z333,Z333⟩,⟨(R u86 Z1070 86),Z3877,(R u86 Z1070 86),(R u86 Z1070 86)⟩,(R Z1760 u97 97),Z2435⟩,⟨⟨Z521,Z3456,Z521,Z521⟩,(R u86 Z1242 86),Z1924,(R u113 Z2720 113)⟩⟩,⟨⟨⟨Z149,(R (R Z2995 u121 121) u124 124),Z149,Z149⟩,⟨Z706,Z3654,Z706,Z706⟩,Z1437,(R u105 Z2151 105)⟩,⟨⟨Z258,Z3223,Z258,Z258⟩,⟨Z953,Z3792,Z953,Z953⟩,Z1595,Z2368⟩,⟨⟨Z352,Z3343,Z352,Z352⟩,⟨(R (R (R u86 Z1146 86) u94 94) u118 118),Z3904,(R (R (R u86 Z1146 86) u94 94) u118 118),(R (R (R u86 Z1146 86) u94 94) u118 118)⟩,Z1796,(R u49 Z2491 49)⟩,⟨⟨(R Z560 u73 73),Z3505,(R Z560 u73 73),(R Z560 u73 73)⟩,(R u25 Z1289 25),Z1955,Z2790⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z2819,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z607,Z3559,Z607,Z607⟩,(R u25 Z1343 25),Z1997⟩,⟨⟨Z177,(R (R u60 (R Z3075 u44 44) 60) u64 64),Z177,Z177⟩,⟨(R Z746 u16 16),Z3697,(R Z746 u16 16),(R Z746 u16 16)⟩,(R u89 Z1491 89),(R u105 Z2211 105)⟩,⟨⟨Z291,Z3252,Z291,Z291⟩,⟨Z989,Z3847,Z989,Z989⟩,Z1650,Z2390⟩,⟨⟨Z471,Z3397,Z471,Z471⟩,Z1185,Z1848,(R u49 Z2586 49)⟩⟩,⟨⟨⟨Z87,(R (R (R Z2861 u40 40) u52 52) u64 64),Z87,Z87⟩,⟨Z638,Z3603,Z638,Z638⟩,(R u89 Z1380 89),Z2023⟩,⟨⟨Z193,(R (R Z3152 u109 109) u121 121),Z193,Z193⟩,⟨(R Z773 u80 80),Z3735,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1557,(R u41 Z2283 41)⟩,⟨⟨Z316,Z3310,Z316,Z316⟩,⟨(R Z1037 u116 116),Z3864,(R Z1037 u116 116),(R Z1037 u116 116)⟩,(R Z1736 u33 33),Z2415⟩,⟨⟨Z501,Z3434,Z501,Z501⟩,(R u86 Z1229 86),Z1887,(R u49 Z2686 49)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u60 Z2960 60),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z688,Z3633,Z688,Z688⟩,(R u60 Z1409 60),(R u41 Z2124 41)⟩,⟨⟨(R u65 Z227 65),(R Z3181 u64 64),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z924,Z3764,Z924,Z924⟩,Z1579,Z2341⟩,⟨⟨Z340,Z3326,Z340,Z340⟩,⟨(R u86 Z1077 86),Z3881,(R u86 Z1077 86),(R u86 Z1077 86)⟩,Z1765,(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨⟨Z531,Z3463,Z531,Z531⟩,Z1246,Z1933,(R Z2731 u118 118)⟩⟩,⟨⟨⟨Z153,(R u60 Z3005 60),Z153,Z153⟩,⟨(R (R Z720 u80 80) u94 94),Z3661,(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,Z1447,Z2170⟩,⟨⟨(R Z268 u22 22),Z3227,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z957 u17 17),Z3808,(R Z957 u17 17),(R Z957 u17 17)⟩,Z1599,Z2372⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3352,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1161,Z3910,Z1161,Z1161⟩,Z1800,(R u113 Z2507 113)⟩,⟨⟨Z567,Z3512,Z567,Z567⟩,(R u25 Z1293 25),(R (R Z1971 u104 104) u118 118),Z2794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z2802,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R (R Z587 u16 16) u44 44),Z3524,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,(R u25 Z1298 25),(R (R Z1976 u104 104) u118 118)⟩,⟨⟨Z158,(R Z3025 u57 57),Z158,Z158⟩,⟨Z735,Z3671,Z735,Z735⟩,(R u25 Z1458 25),(R u41 Z2185 41)⟩,⟨⟨Z277,(R Z3232 u64 64),Z277,Z277⟩,⟨Z969,Z3822,Z969,Z969⟩,Z1605,(R Z2377 u109 109)⟩,⟨⟨Z380,Z3375,Z380,Z380⟩,(R Z1169 u24 24),(R Z1815 u97 97),(R u49 Z2528 49)⟩⟩,⟨⟨⟨Z61,Z2827,Z61,Z61⟩,⟨(R Z616 u80 80),Z3570,(R Z616 u80 80),(R Z616 u80 80)⟩,(R u25 Z1354 25),(R Z2002 u40 40)⟩,⟨⟨Z182,Z3107,Z182,Z182⟩,⟨Z761,Z3706,Z761,Z761⟩,Z1510,Z2258⟩,⟨⟨Z302,Z3262,Z302,Z302⟩,⟨(R (R Z1014 u24 24) u52 52),Z3853,(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,(R (R Z1658 u80 80) u94 94),Z2398⟩,⟨⟨Z477,Z3417,Z477,Z477⟩,Z1190,(R (R Z1869 u104 104) u116 116),(R u49 Z2591 49)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R (R Z2866 u24 24) u40 40) u52 52) u64 64),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z652,Z3611,Z652,Z652⟩,Z1394,(R Z2028 u104 104)⟩,⟨⟨(R u1 Z201 1),Z3163,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z897,Z3747,Z897,Z897⟩,Z1562,(R u41 Z2294 41)⟩,⟨⟨Z323,(R Z3315 u124 124),Z323,Z323⟩,⟨Z1056,Z3870,Z1056,Z1056⟩,Z1752,Z2426⟩,⟨⟨(R Z509 u73 73),Z3445,(R Z509 u73 73),(R Z509 u73 73)⟩,Z1234,Z1900,(R u49 Z2694 49)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z2971 u57 57),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z693 u16 16),Z3644,(R Z693 u16 16),(R Z693 u16 16)⟩,(R u60 Z1414 60),(R u105 Z2144 105)⟩,⟨⟨(R u65 Z238 65),(R (R Z3206 u94 94) u118 118),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z936,Z3773,Z936,Z936⟩,Z1585,Z2346⟩,⟨⟨Z345,Z3333,Z345,Z345⟩,⟨(R u86 Z1124 86),Z3886,(R u86 Z1124 86),(R u86 Z1124 86)⟩,Z1775,Z2473⟩,⟨⟨Z544,Z3493,Z544,Z544⟩,(R u25 Z1261 25),Z1944,Z2746⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z2806,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨(R (R Z591 u16 16) u44 44),Z3539,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,(R u89 Z1318 89),Z1990⟩,⟨⟨Z162,(R (R Z3046 u121 121) u124 124),Z162,Z162⟩,⟨Z739,Z3677,Z739,Z739⟩,(R u25 Z1465 25),(R u105 Z2198 105)⟩,⟨⟨Z284,(R Z3236 u64 64),Z284,Z284⟩,⟨Z979,Z3828,Z979,Z979⟩,(R (R Z1628 u24 24) u64 64),Z2382⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3385,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,(R Z1173 u24 24),(R (R (R Z1839 u40 40) u44 44) u52 52),(R u49 Z2532 49)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2831,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z621,Z3578,Z621,Z621⟩,Z1366,Z2016⟩,⟨⟨Z186,Z3115,Z186,Z186⟩,⟨Z765,Z3713,Z765,Z765⟩,Z1519,Z2267⟩,⟨⟨Z306,Z3294,Z306,Z306⟩,⟨Z1018,Z3857,Z1018,Z1018⟩,Z1725,Z2402⟩,⟨⟨(R Z483 u9 9),Z3424,(R Z483 u9 9),(R Z483 u9 9)⟩,Z1195,Z1874,(R u113 Z2614 113)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z2890 u104 104) u118 118),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z670 u73 73) u109 109),Z3615,(R (R Z670 u73 73) u109 109),(R (R Z670 u73 73) u109 109)⟩,Z1402,(R u41 Z2090 41)⟩,⟨⟨(R u1 Z211 1),Z3168,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R Z905 u17 17) u22 22),Z3756,(R (R Z905 u17 17) u22 22),(R (R Z905 u17 17) u22 22)⟩,Z1569,Z2331⟩,⟨⟨Z330,Z3319,Z330,Z330⟩,⟨(R (R Z1064 u17 17) u22 22),Z3874,(R (R Z1064 u17 17) u22 22),(R (R Z1064 u17 17) u22 22)⟩,Z1756,(R Z2430 u109 109)⟩,⟨⟨Z518,Z3452,Z518,Z518⟩,(R u86 Z1239 86),(R (R Z1918 u97 97) u109 109),Z2705⟩⟩,⟨⟨⟨Z146,Z2992,Z146,Z146⟩,⟨(R Z697 u16 16),Z3651,(R Z697 u16 16),(R Z697 u16 16)⟩,Z1431,(R u105 Z2148 105)⟩,⟨⟨Z249,(R (R Z3210 u94 94) u118 118),Z249,Z249⟩,⟨Z944,Z3783,Z944,Z944⟩,Z1589,Z2354⟩,⟨⟨Z349,Z3339,Z349,Z349⟩,⟨(R (R (R u86 Z1143 86) u94 94) u118 118),Z3898,(R (R (R u86 Z1143 86) u94 94) u118 118),(R (R (R u86 Z1143 86) u94 94) u118 118)⟩,(R Z1788 u33 33),(R (R Z2486 u80 80) u104 104)⟩,⟨⟨Z548,Z3500,Z548,Z548⟩,(R u89 Z1277 89),(R Z1948 u40 40),(R Z2759 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z2816,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z599,Z3553,Z599,Z599⟩,(R Z1340 u94 94),Z1994⟩,⟨⟨Z174,(R u60 Z3056 60),Z174,Z174⟩,⟨Z743,Z3684,Z743,Z743⟩,(R u89 Z1485 89),(R u105 Z2208 105)⟩,⟨⟨Z288,Z3241,Z288,Z288⟩,⟨(R Z985 u81 81),Z3832,(R Z985 u81 81),(R Z985 u81 81)⟩,(R (R (R Z1632 u16 16) u24 24) u64 64),Z2387⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z3393,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,Z1179,(R (R (R Z1843 u40 40) u44 44) u52 52),(R u113 Z2558 113)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2835,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z632,Z3596,Z632,Z632⟩,(R u89 Z1371 89),Z2020⟩,⟨⟨Z190,Z3133,Z190,Z190⟩,⟨Z769,Z3722,Z769,Z769⟩,Z1553,(R u41 Z2277 41)⟩,⟨⟨Z310,Z3304,Z310,Z310⟩,⟨Z1027,Z3861,Z1027,Z1027⟩,Z1729,Z2408⟩,⟨⟨Z498,Z3430,Z498,Z498⟩,Z1199,Z1881,(R Z2626 u116 116)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u60 Z2957 60),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z679,Z3619,Z679,Z679⟩,Z1406,Z2117⟩,⟨⟨(R u65 Z221 65),Z3178,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u86 Z921 86),Z3761,(R u86 Z921 86),(R u86 Z921 86)⟩,Z1573,Z2338⟩,⟨⟨Z334,Z3323,Z334,Z334⟩,⟨(R u86 Z1071 86),Z3878,(R u86 Z1071 86),(R u86 Z1071 86)⟩,(R Z1761 u97 97),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,⟨⟨Z522,Z3458,Z522,Z522⟩,(R u86 Z1243 86),Z1929,(R u113 Z2724 113)⟩⟩,⟨⟨⟨Z150,(R (R Z2996 u121 121) u124 124),Z150,Z150⟩,⟨Z715,Z3656,Z715,Z715⟩,(R Z1442 u124 124),(R u105 Z2152 105)⟩,⟨⟨Z260,Z3224,Z260,Z260⟩,⟨Z954,Z3801,Z954,Z954⟩,Z1596,Z2369⟩,⟨⟨Z353,Z3345,Z353,Z353⟩,⟨(R (R (R u86 Z1147 86) u94 94) u118 118),Z3907,(R (R (R u86 Z1147 86) u94 94) u118 118),(R (R (R u86 Z1147 86) u94 94) u118 118)⟩,Z1797,(R u49 Z2495 49)⟩,⟨⟨(R Z562 u73 73),Z3506,(R Z562 u73 73),(R Z562 u73 73)⟩,(R u25 Z1290 25),Z1957,Z2791⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z2820,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z612 u80 80),Z3560,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u25 Z1344 25),(R Z1998 u40 40)⟩,⟨⟨Z178,(R u60 (R (R Z3076 u44 44) u52 52) 60),Z178,Z178⟩,⟨(R Z747 u16 16),Z3699,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u89 Z1492 89),(R u105 Z2212 105)⟩,⟨⟨(R u86 Z292 86),Z3258,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R Z1010 u24 24),Z3848,(R Z1010 u24 24),(R Z1010 u24 24)⟩,(R (R Z1653 u80 80) u94 94),Z2391⟩,⟨⟨Z472,Z3399,Z472,Z472⟩,Z1186,Z1859,(R u49 Z2587 49)⟩⟩,⟨⟨⟨Z88,(R (R (R Z2862 u24 24) u52 52) u64 64),Z88,Z88⟩,⟨(R Z643 u9 9),Z3604,(R Z643 u9 9),(R Z643 u9 9)⟩,(R u89 Z1381 89),(R Z2024 u104 104)⟩,⟨⟨Z194,(R (R Z3154 u109 109) u121 121),Z194,Z194⟩,⟨(R Z774 u80 80),Z3738,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1558,(R u41 Z2287 41)⟩,⟨⟨Z317,(R Z3311 u124 124),Z317,Z317⟩,⟨(R Z1038 u116 116),Z3866,(R Z1038 u116 116),(R Z1038 u116 116)⟩,(R Z1737 u33 33),Z2416⟩,⟨⟨Z502,Z3436,Z502,Z502⟩,(R u86 Z1230 86),Z1891,(R u49 Z2687 49)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u60 Z2961 60),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z689,Z3637,Z689,Z689⟩,(R u60 Z1410 60),(R u41 Z2125 41)⟩,⟨⟨(R u65 Z231 65),(R Z3182 u64 64),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u86 Z926 86),Z3765,(R u86 Z926 86),(R u86 Z926 86)⟩,Z1581,Z2342⟩,⟨⟨Z341,Z3327,Z341,Z341⟩,⟨(R u86 Z1078 86),Z3882,(R u86 Z1078 86),(R u86 Z1078 86)⟩,Z1770,(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64)⟩,⟨⟨(R Z533 u9 9),Z3464,(R Z533 u9 9),(R Z533 u9 9)⟩,Z1247,Z1934,Z2736⟩⟩,⟨⟨⟨Z154,(R u60 Z3006 60),Z154,Z154⟩,⟨(R (R Z721 u80 80) u94 94),Z3665,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,(R u25 Z1448 25),(R u41 Z2181 41)⟩,⟨⟨(R Z270 u22 22),Z3228,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z960 u17 17),Z3810,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1600,Z2373⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3359,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1165,Z3911,Z1165,Z1165⟩,Z1801,(R u113 Z2511 113)⟩,⟨⟨Z568,Z3514,Z568,Z568⟩,(R u25 Z1294 25),(R Z1972 u104 104),Z2795⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700462 ok700462)
